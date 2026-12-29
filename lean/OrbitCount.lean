import Avoidance

namespace RainbowWindow
variable {α : Type} {a w v : Word α} {k l d n : Nat}

/-- A set partition of the observed coordinates, encoded by its relation.
Outside the prefix all pairs are declared unrelated. -/
abbrev Diagram := Nat → Nat → Prop

def diagram (n : Nat) (w : Word α) : Diagram :=
  fun i j => i < n ∧ j < n ∧ w i = w j

theorem renamed_iff_diagram :
    Renamed n w v ↔ diagram n w = diagram n v := by
  constructor
  · rintro ⟨f,fi,_,hf⟩
    funext i j
    apply propext
    constructor
    · rintro ⟨hi,hj,he⟩
      exact ⟨hi,hj,(hf i hi).symm.trans ((congrArg f he).trans (hf j hj))⟩
    · rintro ⟨hi,hj,he⟩
      exact ⟨hi,hj,fi _ _ ((hf i hi).trans (he.trans (hf j hj).symm))⟩
  · intro h
    have eq (i j : Nat) (hi : i<n) (hj : j<n) : w i = w j ↔ v i = v j := by
      have t := congrFun (congrFun h i) j
      simpa only [diagram,hi,hj,true_and] using Iff.of_eq t
    clear h
    classical
    induction n with
    | zero => exact ⟨id,fun _ _ t => t,fun x => ⟨x,rfl⟩,fun _ _ => by omega⟩
    | succ n ih =>
      obtain ⟨f,fi,fs,hf⟩ := ih (fun i j hi hj => eq i j (by omega) (by omega))
      let x := f (w n)
      let y := v n
      let t (z : α) := if z = x then y else if z = y then x else z
      have tx : t x = y := by simp [t]
      have ty : t y = x := by by_cases e : y=x <;> simp [t,e]
      have tt (z : α) : t (t z) = z := by
        by_cases h : z=x
        · rw [h,tx,ty]
        by_cases g : z=y
        · rw [g,ty,tx]
        simp [t,h,g]
      refine ⟨fun z => t (f z),?_,?_,?_⟩
      · intro b c he
        exact fi b c ((tt _).symm.trans ((congrArg t he).trans (tt _)))
      · intro b
        obtain ⟨c,hc⟩ := fs (t b)
        exact ⟨c,(congrArg t hc).trans (tt b)⟩
      · intro i hi
        by_cases e : i=n
        · subst i; exact tx
        have il : i<n := by omega
        change t (f (w i)) = v i
        by_cases same : w i = w n
        · exact (congrArg (fun z => t (f z)) same).trans
            (tx.trans ((eq i n hi (by omega)).mp same).symm)
        have nx : f (w i) ≠ x := fun h => same (fi _ _ h)
        have ny : f (w i) ≠ y :=
          fun h => same ((eq i n hi (by omega)).mpr ((hf i il).symm.trans h))
        simpa only [t,if_neg nx,if_neg ny] using hf i il

theorem renamed_flags (h : Renamed (d+k) w v) (hj : l ≤ d) :
    Hit k l w ↔ Hit k l v := by
  obtain ⟨f,fi,fs,hf⟩ := h
  exact (rainbow_relabel f fi fs w l (l+k)).symm.trans
    (hit_local hj (fun i => f (w i)) v hf)

/-- A predicate on words induces a set of equivalence classes. -/
def Orbits (n : Nat) (P : Word α → Prop) (D : Diagram) : Prop :=
  ∃ w, P w ∧ diagram n w = D

def Partitions (α : Type) (n : Nat) : Diagram → Prop :=
  Orbits n (fun _ : Word α => True)

/-- The number of partitions of n positions using at most the alphabet's
number of blocks. This is the restricted Bell number in the paper. -/
noncomputable def partitionCount (α : Type) (n : Nat) := sizeOfSet (Partitions α n)

theorem nodup_cover (xs : List α) : ∃ ys : List α, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨[],by simp,fun _ => Iff.rfl⟩
  | cons a xs ih =>
    obtain ⟨ys,hd,he⟩ := ih
    by_cases h : a ∈ ys
    · refine ⟨ys,hd,?_⟩
      intro x
      exact ⟨fun g => List.mem_cons.mpr (Or.inr ((he _).mp g)),
        fun g => (List.mem_cons.mp g).elim (fun e => e.symm ▸ h) (he x).mpr⟩
    · exact ⟨a::ys,List.nodup_cons.mpr ⟨h,hd⟩,fun x => by simp [he]⟩

theorem counts_partitions (ha : Rainbow a 0 k) (n : Nat) :
    Counts (Partitions α n) (partitionCount α n) := by
  obtain ⟨xs,_,he,_⟩ := counts_words ha (a 0) n
  obtain ⟨ys,hd,hy⟩ := nodup_cover (xs.map (diagram n))
  have h : Counts (Partitions α n) ys.length := by
    refine ⟨ys,hd,?_,rfl⟩
    intro D
    rw [hy,List.mem_map]
    constructor
    · rintro ⟨w,_,hw⟩
      exact ⟨w,trivial,hw⟩
    · rintro ⟨w,_,rfl⟩
      refine ⟨cut (a 0) n w,(he _).mpr (cut_padded _ _ _),renamed_iff_diagram.mp ?_⟩
      exact ⟨id,fun _ _ t => t,fun x => ⟨x,rfl⟩,fun i hi => by simp [cut,hi]⟩
  unfold partitionCount
  rw [h.size]
  exact h

theorem counts_orbits_at {P : Word α → Prop} (ha : Rainbow a 0 k)
    (hl : l ≤ d) (hit : ∀ w, P w → Hit k l w)
    (inv : ∀ u v, P u → Renamed (d+k) u v → P v)
    (h : Counts (Closed (a 0) k d (fun w => Front a k (shift l w) ∧ P w)) n) :
    Counts (Orbits (d+k) P) n := by
  apply h.transport (diagram (d+k))
  · intro w hw; exact ⟨w,hw.2.2,rfl⟩
  · intro u v hu hv he
    exact normalized_equal ha (by omega) hu.1 hv.1 hu.2.1 hv.2.1 (renamed_iff_diagram.mpr he)
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨v,pad,fr,ren,_⟩ := normalize_at ha hl (hit _ hw) (a 0)
    exact ⟨v,⟨pad,fr,inv w v hw ren⟩,(renamed_iff_diagram.mp ren).symm⟩

/-- The product counts actual orbits, with no endpoint assumptions. -/
theorem orbit_product (ha : Rainbow a 0 k) (l r : Nat) (ds : List Nat)
    (pos : ∀ d ∈ ds, 0 < d) :
    Counts (Orbits (l+(ds.sum+r)+k) (ExactFlags (α := α) k l ds r))
      (tailCount a k l * (gapProduct (returnCount a k) ds * tailCount a k r)) := by
  apply counts_orbits_at ha (by omega : l ≤ l+(ds.sum+r)) (fun _ h => exact_anchor h)
    _ (counts_normalized_profile ha ha (a 0) l r ds pos)
  intro u v hu he j hj
  exact (renamed_flags he hj).symm.trans (hu _ hj)

theorem orbit_earliest (ha : Rainbow a 0 k) (hl : l ≤ d) :
    Counts (Orbits (d+k) (Earliest (α := α) k l)) (tailCount a k l * k^(d-l)) := by
  apply counts_orbits_at ha hl (fun _ h => h.1) _ (counts_earliest_normalized ha ha (a 0) hl)
  intro u v hu he
  exact ⟨(renamed_flags he hl).mp hu.1,
    fun j hj hh => hu.2 j hj ((renamed_flags he (by omega)).mpr hh)⟩

theorem orbit_has_hit (ha : Rainbow a 0 k) (d : Nat) :
    Counts (Orbits (d+k) (fun w : Word α => ¬ Misses k d w)) (hitClassSum a k d) := by
  have t := counts_sum (List.range (d+1)) List.nodup_range
    (fun l => Orbits (d+k) (Earliest (α := α) k l))
    (fun l => tailCount a k l * k^(d-l))
    (fun _ hi => orbit_earliest ha (Nat.le_of_lt_succ (List.mem_range.mp hi))) (by
      rintro i j hi hj D ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
      have ren := renamed_iff_diagram.mpr (eu.trans ev.symm)
      have hi' := Nat.le_of_lt_succ (List.mem_range.mp hi)
      have hh : Earliest k i v :=
        ⟨(renamed_flags ren hi').mp hu.1,
         fun p hp hit => hu.2 p hp ((renamed_flags ren (by omega)).mpr hit)⟩
      exact earliest_unique hh hv)
  apply t.congr
  intro D
  constructor
  · rintro ⟨i,hi,w,hw,eq⟩
    exact ⟨w,fun bad => bad i (Nat.le_of_lt_succ (List.mem_range.mp hi)) hw.1,eq⟩
  · rintro ⟨w,hw,eq⟩
    rcases earliest_or_misses k d w with bad | ⟨i,hi,hit⟩
    · exact False.elim (hw bad)
    · exact ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),w,hit,eq⟩

/-- Empty flags require subtraction from all partitions, not division by k!. -/
theorem orbit_empty (ha : Rainbow a 0 k) (d : Nat) :
    Counts (Orbits (d+k) (Misses (α := α) k d))
      (partitionCount α (d+k) - hitClassSum a k d) := by
  have all := counts_partitions ha (d+k)
  have bad := all.restrict (Q := Orbits (d+k) (Misses (α := α) k d))
    (fun _ ⟨w,_,eq⟩ => ⟨w,trivial,eq⟩)
  have split := bad.union (orbit_has_hit ha d) (by
    rintro D ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
    have ren := renamed_iff_diagram.mpr (eu.trans ev.symm)
    exact hv (fun j hj hit => hu j hj ((renamed_flags ren hj).mpr hit)))
  have eq := all.unique (split.congr (by
    intro D
    constructor
    · rintro (⟨w,_,h⟩ | ⟨w,_,h⟩) <;> exact ⟨w,trivial,h⟩
    · rintro ⟨w,_,h⟩
      by_cases test : Misses k d w
      · exact Or.inl ⟨w,test,h⟩
      · exact Or.inr ⟨w,test,h⟩))
  rw [eq,Nat.add_sub_cancel]
  exact bad

#print axioms renamed_iff_diagram
#print axioms renamed_flags
#print axioms nodup_cover
#print axioms counts_partitions
#print axioms counts_orbits_at
#print axioms orbit_product
#print axioms orbit_earliest
#print axioms orbit_has_hit
#print axioms orbit_empty
end RainbowWindow
