import FailureRuns

namespace RainbowWindow
variable {α : Type} {S : Nat → Prop} {k m d i j u v p : Nat} {a w : Word α}

theorem distinct_missing (h : CoverFlags m d S w)
    (r : FailureRun S u i) (s : FailureRun S v j) (lt : u<v) (hj : j≤d)
    (_il : i<p) (ih : p≤i+m) (jl : j<p) (_jh : p≤j+m)
    {x y : α} (nx : ¬ Occurs w i (i+m) x) (ny : ¬ Occurs w j (j+m) y) :
    x ≠ y := by
  intro e
  subst y
  obtain ⟨gap,hit⟩ := r.gap s lt
  have := s.1
  obtain ⟨t,l,tb,eq⟩ := (h _ (by omega)).mpr hit x
  by_cases left : t < i+m
  · exact nx ⟨t,by omega,left,eq⟩
  exact ny ⟨t,by omega,by omega,eq⟩

/-- Each of the failure runs through p needs a distinct missing colour.
The colour actually sitting at p is different from all of them. -/
theorem sparse_necessary (ha : Rainbow a 0 k) (h : CoverFlags m d S w) :
    SparseRuns k m d S := by
  intro p xs nd sub
  have choose (u : Nat) : ∃ x, u ∈ xs → ∃ j, j ≤ d ∧ FailureRun S u j ∧
      j < p ∧ p ≤ j+m ∧ ¬ Occurs w j (j+m) x := by
    by_cases mem : u ∈ xs
    · obtain ⟨j,hj,r,lt,le⟩ := sub u mem
      obtain ⟨x,miss⟩ := missing_if_bad (w:=w) (m:=m) (j:=j)
        (fun c => r.2.2 _ r.1 (by omega) ((h j hj).mp c))
      exact ⟨x,fun _ => ⟨j,hj,r,lt,le,miss⟩⟩
    exact ⟨a 0,fun b => False.elim (mem b)⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice choose
  have diff : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro u v hu hv ne
    obtain ⟨i,hi,r,il,ih,nx⟩ := hf u hu
    obtain ⟨j,hj,s,jl,jh,ny⟩ := hf v hv
    by_cases lt : u<v
    · exact distinct_missing h r s lt hj il ih jl jh nx ny
    exact Ne.symm (distinct_missing h s r (by omega) hi jl jh il ih ny nx)
  have extra : w (p-1) ∉ xs.map f := by
    intro mem
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp mem
    obtain ⟨j,_,_,lt,le,nx⟩ := hf u hu
    exact nx ⟨p-1,by omega,by omega,eq.symm⟩
  obtain ⟨ys,_,all,len⟩ := frame_counts ha
  have incl : w (p-1) :: xs.map f ⊆ ys := fun {x} _ => (all x).mpr trivial
  have size := nodup_le_of_subset (List.nodup_cons.mpr ⟨extra,diff⟩) incl
  simpa [len] using size

#print axioms distinct_missing
#print axioms sparse_necessary
end RainbowWindow
