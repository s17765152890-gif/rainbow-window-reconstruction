import CoverRealization

namespace RainbowWindow
variable {α : Type} {S : Nat → Prop} {k m d p u v : Nat} {a : Word α}

/-- Put the first visible test from each run into consecutive bins of
size two. Different runs cannot go into the same bin. -/
def runBin (m p u : Nat) := (u-(p-m))/2

theorem runBin_lt (hu : Held m d S p u) (hv : Held m d S p v) (lt : u<v) :
    runBin m p u < runBin m p v := by
  obtain ⟨i,_,r,_,hi⟩ := hu
  obtain ⟨j,_,s,_,_⟩ := hv
  have := r.1
  have := (r.gap s lt).1
  unfold runBin
  omega

theorem sparse_short (limit : min m (d+1) + 2 ≤ 2*k) (S : Nat → Prop) (hk : 1≤k) :
    SparseRuns k m d S := by
  intro p xs nd sub
  have bins : (xs.map (runBin m p)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro u v hu hv ne eq
    by_cases lt : u<v
    · exact (Nat.ne_of_lt (runBin_lt (sub u hu) (sub v hv) lt)) eq
    exact (Nat.ne_of_lt (runBin_lt (sub v hv) (sub u hu) (by omega))) eq.symm
  have incl : xs.map (runBin m p) ⊆ List.range (k-1) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨j,hj,r,lt,_⟩ := sub u hu
    have := r.1
    apply List.mem_range.mpr
    unfold runBin
    omega
  have le := nodup_le_of_subset bins incl
  rw [List.length_map,List.length_range] at le
  omega

/-- An alternating segment of 2k-1 tests with failures at even sites
provides k distinct obstructions at the same position. -/
theorem alternating_obstruction (large : 2*k < min m (d+1) + 2) :
    ¬ SparseRuns k m d (fun j => j%2=1) := by
  intro sp
  let xs := (List.range k).map (fun i => 2*i)
  have nd : xs.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro u v _ _ ne eq
    omega
  have held (u : Nat) (hu : u ∈ xs) : Held m d (fun j => j%2=1) (2*k-1) u := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    have := List.mem_range.mp hi
    refine ⟨2*i,by omega,⟨by omega,?_,?_⟩,by omega,by omega⟩
    · by_cases z : i=0
      · exact Or.inl (by omega)
      exact Or.inr (by omega)
    · intro j l r
      omega
  have impossible := sp (2*k-1) xs nd held
  simp [xs] at impossible

/-- All binary strings of test outcomes occur exactly in this range.
The minimum handles a short observation horizon. -/
theorem universal_coverage (ha : Rainbow a 0 k) (hk : 2≤k) (m d : Nat) :
    (∀ S : Nat → Prop, ∃ w : Word α, CoverFlags m d S w) ↔
      k ≤ m ∧ min m (d+1) + 2 ≤ 2*k := by
  constructor
  · intro all
    obtain ⟨w,h⟩ := all (fun _ => True)
    have le := covers_length ha ((h 0 (Nat.zero_le _)).mpr trivial)
    refine ⟨le,?_⟩
    by_cases limit : min m (d+1) + 2 ≤ 2*k
    · exact limit
    obtain ⟨v,hv⟩ := all (fun j => j%2=1)
    exact False.elim (alternating_obstruction (by omega) (sparse_necessary ha hv))
  rintro ⟨le,limit⟩ S
  exact (cover_realizable_iff ha le d S).mpr (sparse_short limit S (by omega))

#print axioms runBin_lt
#print axioms sparse_short
#print axioms alternating_obstruction
#print axioms universal_coverage
end RainbowWindow
