import RunSchedule

namespace RainbowWindow
variable {α : Type} {S : Nat → Prop} {k m d i j p : Nat} {a w : Word α}

theorem scheduled_failure (h : Scheduled m d S w (d+m+1)) (hj : j≤d) (no : ¬ S j) :
    ¬ Covers m j (shift 1 w) := by
  obtain ⟨u,r⟩ := failure_has_start no
  intro cover
  obtain ⟨q,l,t,eq⟩ := cover (w u)
  have held : Held m d S (1+q) u := ⟨j,hj,r,by omega,by omega⟩
  exact (h _ (by omega : 1+q < d+m+1)).1 u held eq.symm

/-- If a desired hit missed a colour, that colour would have to be
free at every step inside the hit. A reservation beginning inside
uses this colour, and one beginning earlier must release it in time. -/
theorem missing_free (h : Scheduled m d S w (d+m+1)) (hj : j≤d) (yes : S j)
    {x : α} (miss : ¬ Occurs w (j+1) (j+m+1) x) (l : j<p) (r : p≤j+m) :
    FreeAt m d S w p x := by
  intro u hold eq
  have before := hold.before
  by_cases after : j<u
  · exact miss ⟨u,by omega,by omega,eq⟩
  have abs : ¬ Held m d S (j+m) u := by
    rintro ⟨t,_,run,_,le⟩
    exact run.2.2 j (by omega) (by omega) yes
  obtain ⟨q,lo,hi,rel⟩ := released_by hold r abs
  have same := (h q (by omega)).2.1 u rel
  exact miss ⟨q,by omega,by omega,same.trans eq⟩

theorem scheduled_success (ha : Rainbow a 0 k) (hm : k≤m)
    (h : Scheduled m d S w (d+m+1)) (hj : j≤d) (yes : S j) :
    Covers m j (shift 1 w) := by
  intro x
  have seen : Occurs w (j+1) (j+m+1) x := by
    apply Classical.byContradiction
    intro miss
    have diff (i p : Nat) (il : j<i) (lt : i<p) (ph : p≤j+m) : w i ≠ w p := by
      intro eq
      have free := missing_free h hj yes miss (by omega : j<p) ph
      have seen := (h p (by omega)).2.2 i lt (by omega) eq x free
      obtain ⟨q,lo,hi,e⟩ := seen
      exact miss ⟨q,by omega,by omega,e⟩
    let v := shift (j+1) w
    have unique : Unique v 0 m := by
      intro i p _ il _ pl he
      by_cases lt : i<p
      · exact False.elim (diff (j+1+i) (j+1+p) (by omega) (by omega) (by omega) he)
      by_cases gt : p<i
      · exact False.elim (diff (j+1+p) (j+1+i) (by omega) (by omega) (by omega) he.symm)
      omega
    have absent : x ∉ letters v m := by
      intro mem
      have seen := (offset_occurs w (j+1) m x).mp ((letters_mem v m x).mp mem)
      exact miss (by rwa [show j+m+1=j+1+m by omega])
    have nd := List.nodup_cons.mpr ⟨absent,letters_nodup unique (Nat.le_refl _)⟩
    obtain ⟨ys,_,all,len⟩ := frame_counts ha
    have le := nodup_le_of_subset nd (ys:=ys) (fun {y} _ => (all y).mpr trivial)
    simp only [List.length_cons,letters,List.length_map,List.length_range,len] at le
    omega
  obtain ⟨q,l,r,eq⟩ := seen
  exact ⟨q-1,by omega,by omega,by simpa [shift,show 1+(q-1)=q by omega] using eq⟩

/-- At every width at least the alphabet size, the local obstruction
by k overlapping failure runs is the only obstruction. -/
theorem cover_realizable_iff (ha : Rainbow a 0 k) (hm : k≤m) (d : Nat) (S : Nat → Prop) :
    (∃ w : Word α, CoverFlags m d S w) ↔ SparseRuns k m d S := by
  constructor
  · rintro ⟨w,h⟩
    exact sparse_necessary ha h
  intro sp
  obtain ⟨w,h⟩ := scheduled_exists ha sp (d+m+1)
  refine ⟨shift 1 w,?_⟩
  intro j hj
  exact ⟨fun cover => Classical.byContradiction (fun no => scheduled_failure h hj no cover),
    scheduled_success ha hm h hj⟩

theorem narrow_realizable_iff (ha : Rainbow a 0 k) (hm : m<k) (d : Nat) (S : Nat → Prop) :
    (∃ w : Word α, CoverFlags m d S w) ↔ ∀ j, j≤d → ¬ S j := by
  constructor
  · rintro ⟨w,h⟩ j hj yes
    have le := covers_length ha ((h j hj).mpr yes)
    omega
  intro no
  refine ⟨a,fun j hj => iff_of_false ?_ (no j hj)⟩
  intro cover
  have le := covers_length ha cover
  omega

#print axioms scheduled_failure
#print axioms missing_free
#print axioms scheduled_success
#print axioms cover_realizable_iff
#print axioms narrow_realizable_iff
end RainbowWindow
