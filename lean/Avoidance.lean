import Normalization

namespace RainbowWindow
variable {α : Type} {k d l n : Nat} {a w : Word α} {c : α}

def Earliest (k l : Nat) (w : Word α) : Prop :=
  Hit k l w ∧ ∀ j, j < l → ¬ Hit k j w

def Misses (k d : Nat) (w : Word α) : Prop :=
  ∀ j, j ≤ d → ¬ Hit k j w

theorem earliest_unique {i j : Nat} (hi : Earliest k i w) (hj : Earliest k j w) :
    i = j := by
  by_cases e : i < j
  · exact False.elim (hj.2 i e hi.1)
  by_cases f : j < i
  · exact False.elim (hi.2 j f hj.1)
  omega

theorem earliest_or_misses (k d : Nat) (w : Word α) :
    Misses k d w ∨ ∃ j, j ≤ d ∧ Earliest k j w := by
  induction d with
  | zero =>
    by_cases h : Hit k 0 w
    · exact Or.inr ⟨0,by omega,h,fun _ _ => by omega⟩
    · exact Or.inl (fun j hj => by rwa [show j=0 by omega])
  | succ d ih =>
    rcases ih with h | ⟨j,hj,he⟩
    · by_cases t : Hit k (d+1) w
      · exact Or.inr ⟨d+1,by omega,t,fun i hi => h i (by omega)⟩
      left
      intro j hj
      by_cases hh : j ≤ d
      · exact h j hh
      · rwa [show j=d+1 by omega]
    · exact Or.inr ⟨j,by omega,he⟩

theorem counts_earliest_normalized {b : Word α} (ha : Rainbow a 0 k)
    (hb : Rainbow b 0 k) (c : α) (hl : l ≤ d) :
    Counts (Closed c k d (fun w => Front b k (shift l w) ∧ Earliest k l w))
      (tailCount a k l * k^(d-l)) := by
  have t := counts_paste (Q := fun _ => True) (e := d-l)
    (left_local b k l) (counts_left ha hb c l)
    (fun u _ => counts_extensions (frame_counts ha) c (shift l u) k (d-l))
  rw [show l+(d-l)=d by omega] at t
  apply t.congr
  intro w
  constructor
  · rintro ⟨pad,⟨fr,h⟩,_⟩
    have hit : Hit k 0 (shift l w) := by simpa [Hit] using front_hit hb fr
    exact ⟨pad,fr,(hit_shift k l 0 w).mp hit,h⟩
  · rintro ⟨pad,fr,_,h⟩
    exact ⟨pad,⟨fr,h⟩,trivial⟩

theorem counts_earliest (ha : Rainbow a 0 k) (c : α) (hl : l ≤ d) :
    Counts (Closed c k d (Earliest k l)) (fact k * (tailCount a k l * k^(d-l))) :=
  counts_by_frame ha (fun _ h => h.1) (fun _ hb => counts_earliest_normalized ha hb c hl)

theorem counts_words (ha : Rainbow a 0 k) (c : α) (n : Nat) :
    Counts (Padded c n) (k^n) := by
  have t := counts_extensions (frame_counts ha) c a 0 n
  apply t.congr
  intro w
  exact ⟨fun h => h.1,fun h => ⟨h,fun _ _ => by omega,trivial⟩⟩

noncomputable def hitClassSum (a : Word α) (k d : Nat) :=
  ((List.range (d+1)).map (fun l => tailCount a k l * k^(d-l))).sum

theorem sum_mul_left (f : Nat → Nat) (xs : List Nat) (a : Nat) :
    (xs.map (fun i => a * f i)).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

theorem counts_has_hit (ha : Rainbow a 0 k) (c : α) (d : Nat) :
    Counts (Closed c k d (fun w => ¬ Misses k d w))
      (fact k * hitClassSum a k d) := by
  let f := fun l => tailCount a k l * k^(d-l)
  have h := counts_sum (List.range (d+1)) List.nodup_range
    (fun l => Closed c k d (Earliest k l)) (fun i => fact k * f i)
    (fun _ hi => counts_earliest ha c (Nat.le_of_lt_succ (List.mem_range.mp hi)))
    (fun _ _ _ _ _ hu hv => earliest_unique hu.2 hv.2)
  rw [sum_mul_left] at h
  apply h.congr
  intro w
  constructor
  · rintro ⟨i,hi,pad,hh⟩
    exact ⟨pad,fun hno => hno i (Nat.le_of_lt_succ (List.mem_range.mp hi)) hh.1⟩
  · rintro ⟨pad,hh⟩
    rcases earliest_or_misses k d w with bad | ⟨i,hi,hit⟩
    · exact False.elim (hh bad)
    · exact ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),pad,hit⟩

/-- Empty flags do not give a free action on words. This is the labeled count. -/
theorem counts_misses (ha : Rainbow a 0 k) (c : α) (d : Nat) :
    Counts (Closed c k d (Misses k d))
      (k^(d+k) - fact k * hitClassSum a k d) := by
  have total := counts_words ha c (d+k)
  have bad := total.restrict (Q := Closed c k d (Misses k d)) (fun _ h => h.1)
  have split := bad.union (counts_has_hit ha c d) (fun _ h g => g.2 h.2)
  have equal := total.unique (split.congr (by
    intro w
    exact ⟨fun h => h.elim And.left And.left,
      fun h => (Classical.em (Misses k d w)).elim
        (fun g => Or.inl ⟨h,g⟩) (fun g => Or.inr ⟨h,g⟩)⟩))
  rw [equal,Nat.add_sub_cancel]
  exact bad

#print axioms earliest_unique
#print axioms earliest_or_misses
#print axioms counts_earliest_normalized
#print axioms counts_earliest
#print axioms counts_words
#print axioms sum_mul_left
#print axioms counts_has_hit
#print axioms counts_misses
end RainbowWindow
