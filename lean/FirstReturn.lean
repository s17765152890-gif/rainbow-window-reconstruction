import ProfileCounting

namespace RainbowWindow
variable {α : Type} {a w : Word α} {k d i j : Nat}

theorem first_unique (hi : First k i w) (hj : First k j w) : i = j := by
  by_cases h : i < j
  · exact False.elim (hj.2.2 i hi.1 h hi.2.1)
  by_cases g : j < i
  · exact False.elim (hi.2.2 j hj.1 g hj.2.1)
  omega

theorem first_of_hit (hd : 0 < d) (h : Hit k d w) : ∃ i, i ≤ d ∧ First k i w := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases earlier : ∃ j, 0 < j ∧ j < d ∧ Hit k j w
    · obtain ⟨j,hj,hjd,hj'⟩ := earlier
      obtain ⟨i,hi,hfirst⟩ := ih j hjd hj hj'
      exact ⟨i,by omega,hfirst⟩
    · exact ⟨d,Nat.le_refl _,hd,h,fun j hj hjd he => earlier ⟨j,hj,hjd,he⟩⟩

theorem counts_first_part (ha : Rainbow a 0 k) (hi : i ≤ d) :
    Counts (fun w => ExtendsFrom (a 0) a k d (Hit k d) w ∧ First k i w)
      (returnCount a k i * allCount a k (d-i)) := by
  have t := counts_extend (first_profile k i).localOn (counts_first ha ha (a 0) i)
    (Q := Hit k (d-i)) (e := d-i)
    (fun u hu => counts_all ha (hit_frame hu.2.2.2.1) (a 0) (d-i))
  have eq : i+(d-i) = d := by omega
  rw [eq] at t
  apply t.congr
  intro w
  have hs := hit_shift k i (d-i) w
  rw [eq] at hs
  unfold ExtendsFrom Closed
  simp only [hs]
  exact ⟨fun ⟨pad,fr,hf,hd⟩ => ⟨⟨pad,fr,hd⟩,hf⟩,
         fun ⟨⟨pad,fr,hd⟩,hf⟩ => ⟨pad,fr,hf,hd⟩⟩

/-- The coefficient at d of A = 1 + F A, for every positive d.
List.range d supplies indices 0,...,d-1 and the summation uses i+1. -/
theorem first_return_convolution (ha : Rainbow a 0 k) (hd : 0 < d) :
    allCount a k d =
      ((List.range d).map (fun i => returnCount a k (i+1) * allCount a k (d-(i+1)))).sum := by
  let parts (i : Nat) (w : Word α) :=
    ExtendsFrom (a 0) a k d (Hit k d) w ∧ First k (i+1) w
  have h := counts_sum (List.range d) List.nodup_range parts
    (fun i => returnCount a k (i+1) * allCount a k (d-(i+1)))
    (fun i hi => counts_first_part ha (List.mem_range.mp hi))
    (fun _ _ _ _ _ hu hv => Nat.succ.inj (first_unique hu.2 hv.2))
  apply (counts_all ha ha (a 0) d).unique
  apply h.congr
  intro w
  constructor
  · rintro ⟨_,_,hw,_⟩
    exact hw
  · intro hw
    obtain ⟨i,hi,hf⟩ := first_of_hit hd hw.2.2
    have hp := hf.1
    exact ⟨i-1,List.mem_range.mpr (by omega),hw,by rwa [show i-1+1=i by omega]⟩

theorem allCount_zero (ha : Rainbow a 0 k) : allCount a k 0 = 1 := by
  apply (counts_all ha ha (a 0) 0).unique
  apply (counts_no_extension (a 0) a k).congr
  intro w
  exact ⟨fun h => ⟨h.1,h.2.1,by simpa [Hit] using front_hit ha h.2.1⟩,
    fun h => ⟨h.1,h.2.1,trivial⟩⟩

theorem returnCount_zero (ha : Rainbow a 0 k) : returnCount a k 0 = 0 :=
  (counts_first ha ha (a 0) 0).unique
    (counts_zero (fun _ h => Nat.lt_irrefl _ h.2.2.1))

theorem tailCount_zero (ha : Rainbow a 0 k) : tailCount a k 0 = 1 := by
  apply (counts_quiet ha ha (a 0) 0).unique
  apply (counts_no_extension (a 0) a k).congr
  intro w
  exact ⟨fun h => ⟨h.1,h.2.1,fun _ _ _ => by omega⟩, fun h => ⟨h.1,h.2.1,trivial⟩⟩

/-- There are k choices to extend a quiet segment by one letter.
The last test either fails again or is a first return. -/
theorem tailCount_step (ha : Rainbow a 0 k) (r : Nat) :
    k * tailCount a k r = tailCount a k (r+1) + returnCount a k (r+1) := by
  have t := counts_extend (Q := fun _ => True) (quiet_profile k r).localOn
    (counts_quiet ha ha (a 0) r)
    (fun u _ => counts_one_extension (frame_counts ha) (a 0) (shift r u) k)
  have v := (counts_quiet ha ha (a 0) (r+1)).union (counts_first ha ha (a 0) (r+1))
    (fun w hw hf => hw.2.2 (r+1) (by omega) (by omega) hf.2.2.2.1)
  rw [Nat.mul_comm]
  apply t.unique
  apply v.congr
  intro w
  constructor
  · rintro (⟨pad,fr,h⟩ | ⟨pad,fr,_,_,h⟩)
    · exact ⟨pad,fr,fun j hj he => h j hj (by omega),trivial⟩
    · exact ⟨pad,fr,fun j hj he => h j hj (by omega),trivial⟩
  · rintro ⟨pad,fr,h,_⟩
    by_cases hit : Hit k (r+1) w
    · exact Or.inr ⟨pad,fr,by omega,hit,fun j hj he => h j hj (by omega)⟩
    · left
      refine ⟨pad,fr,?_⟩
      intro j hj he
      by_cases hh : j ≤ r
      · exact h j hj hh
      · rwa [show j = r+1 by omega]

theorem sum_snoc_nat (xs : List Nat) (a : Nat) : (xs ++ [a]).sum = xs.sum+a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

/-- Isolate the last term. This also proves natural subtraction is exact. -/
theorem first_return_recurrence (ha : Rainbow a 0 k) (d : Nat) :
    returnCount a k (d+1) = allCount a k (d+1) -
      ((List.range d).map (fun i => returnCount a k (i+1) * allCount a k (d-i))).sum := by
  have h := first_return_convolution ha (by omega : 0 < d+1)
  rw [List.range_succ,List.map_append,List.map_singleton,sum_snoc_nat] at h
  simp only [Nat.add_sub_add_right, Nat.sub_self, allCount_zero ha,Nat.mul_one] at h
  omega

#print axioms first_unique
#print axioms first_of_hit
#print axioms counts_first_part
#print axioms first_return_convolution
#print axioms allCount_zero
#print axioms returnCount_zero
#print axioms tailCount_zero
#print axioms tailCount_step
#print axioms sum_snoc_nat
#print axioms first_return_recurrence
end RainbowWindow
