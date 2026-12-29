import IntervalRecords

namespace RainbowWindow
variable {α : Type} {Z : Nat → Nat → Prop} {k n p u v s t : Nat} {a w : Word α}

/-- Two incomparable intervals overlapping at p cannot both omit the
same letter, since their union must be positive in the exact record. -/
theorem overlap_different (h : Antichain k n Z) (g : FullRecord k n Z w)
    (l : Z u v) (r : Z s t) (lt : u<s) (overlap : s<v)
    {x y : α} (mx : ¬ Occurs w u v x) (my : ¬ Occurs w s t y) : x ≠ y := by
  intro e
  subst y
  have high : v<t := by
    by_cases le : t≤v
    · have := (h.maximal r l (by omega) le).1
      omega
    omega
  have len := (h.bounds l).1
  have good : ¬ InBad Z u t := by
    rintro ⟨i,j,z,lo,hi⟩
    have := (h.maximal l z lo (by omega)).2
    omega
  obtain ⟨i,lo,hi,eq⟩ := (g u t (by omega) (h.bounds r).2).mpr good x
  by_cases left : i<v
  · exact mx ⟨i,lo,left,eq⟩
  exact my ⟨i,by omega,hi,eq⟩

/-- The necessary bound uses the alphabet size even when the record
retains maximal failures shorter than that size. -/
theorem interval_necessary {d : Nat} (ha : Rainbow a 0 k)
    (h : Antichain d n Z) (g : FullRecord d n Z w) : DepthBelow k Z := by
  intro p xs nd sub
  have witness (u : Nat) : ∃ x, u ∈ xs → ∃ v, Z u v ∧ u<p ∧ p≤v ∧ ¬ Occurs w u v x := by
    by_cases mem : u ∈ xs
    · obtain ⟨v,z,lo,hi⟩ := sub u mem
      have miss : ∃ x, ¬ Occurs w u v x := by
        apply Classical.byContradiction
        intro no
        have all (x : α) : Occurs w u v x :=
          Classical.byContradiction (fun nx => no ⟨x,nx⟩)
        exact (g u v (h.bounds z).1 (h.bounds z).2).mp all ⟨u,v,z,by omega,by omega⟩
      obtain ⟨x,mx⟩ := miss
      exact ⟨x,fun _ => ⟨v,z,lo,hi,mx⟩⟩
    exact ⟨a 0,fun e => False.elim (mem e)⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice witness
  have different : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro u s hu hs ne
    obtain ⟨v,l,ul,vr,mx⟩ := hf u hu
    obtain ⟨t,r,sl,tr,my⟩ := hf s hs
    by_cases lt : u<s
    · exact overlap_different h g l r lt (by omega) mx my
    exact Ne.symm (overlap_different h g r l (by omega) (by omega) my mx)
  have extra : w (p-1) ∉ xs.map f := by
    intro present
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp present
    obtain ⟨v,_,lo,hi,mx⟩ := hf u hu
    exact mx ⟨p-1,by omega,by omega,eq.symm⟩
  obtain ⟨ys,_,al,len⟩ := frame_counts ha
  have nd' := List.nodup_cons.mpr ⟨extra,different⟩
  have le := nodup_le_of_subset nd' (ys:=ys) (fun {x} _ => (al x).mpr trivial)
  simpa [len] using le

/-- Exact all-width characterization. Shorter windows cannot cover the
alphabet. Among the remaining windows, prescribe an antichain of maximal
failures. A solution exists exactly when its depth is less than k. -/
theorem all_widths_iff (ha : Rainbow a 0 k) (hk : 2≤k) (h : Antichain k n Z) :
    (∃ w : Word α, FullRecord k n Z w) ↔ DepthBelow k Z := by
  exact ⟨fun ⟨_,g⟩ => interval_necessary ha h g,interval_sufficient ha hk h⟩

#print axioms overlap_different
#print axioms interval_necessary
#print axioms all_widths_iff
end RainbowWindow
