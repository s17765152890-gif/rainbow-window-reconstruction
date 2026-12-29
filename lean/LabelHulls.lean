import CutLabels

namespace RainbowWindow
variable {α : Type} {k n t i j u v p q : Nat} {a : Word α}
  {L R c : Nat → Nat} {H : Nat → Nat → Prop}

structure LabelBlock (t : Nat) (c : Nat → Nat) (i j : Nat) : Prop where
  order : i≤j
  last : j<t
  same : c i=c j
  extremes : ∀ r, r<t → c r=c i → i≤r ∧ r≤j

def Hulls (t : Nat) (L R c : Nat → Nat) (u v : Nat) :=
  ∃ i j, LabelBlock t c i j ∧ u=L i ∧ v=R j

theorem LabelBlock.unique (b : LabelBlock t c i j) (g : LabelBlock t c u v)
    (e : c i=c u) : i=u ∧ j=v := by
  have first := b.order
  have last := b.last
  have first' := g.order
  have last' := g.last
  have := (b.extremes u (by omega) e.symm).1
  have := (g.extremes i (by omega) e).1
  have := (b.extremes v last' (g.same.symm.trans e.symm)).2
  have := (g.extremes j last (b.same.symm.trans e)).2
  omega

theorem label_block_exists (t : Nat) (c : Nat → Nat) (hp : p<t) :
    ∃ i j, LabelBlock t c i j ∧ i≤p ∧ p≤j := by
  let A i := i<t ∧ c i=c p
  obtain ⟨i,⟨hi,e⟩,min⟩ := least_witness A p ⟨hp,rfl⟩
  let B d := ∃ j, j<t ∧ c j=c p ∧ d=t-j
  obtain ⟨d,⟨j,hj,f,eq⟩,max⟩ := least_witness B (t-p) ⟨p,hp,rfl,rfl⟩
  have span (r : Nat) (hr : r<t) (same : c r=c i) : i≤r ∧ r≤j := by
    have lo : ¬ r<i := fun lt => min r lt ⟨hr,same.trans e⟩
    have hi' : ¬ t-r<d := fun lt => max (t-r) lt ⟨r,hr,same.trans e,rfl⟩
    omega
  have both := span p hp e.symm
  exact ⟨i,j,⟨by omega,hj,e.trans f.symm,span⟩,both⟩

theorem hull_antichain (f : OrderedFailures k n t L R) (g : CutLabels k t L R H c) :
    Antichain k n (Hulls t L R c) := by
  constructor
  · rintro _ _ ⟨i,j,b,rfl,rfl⟩
    have le := b.order
    have last := b.last
    have := (f.bounds i (by omega)).1
    have := f.right_le le last
    exact ⟨by omega,(f.bounds _ last).2⟩
  rintro _ _ _ _ ⟨i,j,b,rfl,rfl⟩ ⟨u,v,e,rfl,rfl⟩ l r
  have := b.order
  have := b.last
  have := e.order
  have := e.last
  have le : u≤i := by
    by_cases lt : i<u
    · have := f.left _ _ lt (by omega)
      omega
    omega
  have hi : j≤v := by
    by_cases lt : v<j
    · have := f.right _ _ lt (by omega)
      omega
    omega
  have := g.mono _ _ le (by omega)
  have := g.mono _ _ hi (by omega)
  have := b.same
  have := e.same
  obtain ⟨rfl,rfl⟩ := b.unique e (by omega)
  exact ⟨rfl,rfl⟩

theorem hull_data (f : OrderedFailures k n t L R) (g : CutLabels k t L R H c) :
    ExtendsData H (FailureData t L R) (Hulls t L R c) := by
  constructor
  · rintro u v yes ⟨_,_,⟨i,j,b,rfl,rfl⟩,l,r⟩
    exact (Nat.ne_of_lt (g.split i j b.order b.last u v yes l r)) b.same
  rintro _ _ ⟨p,hp,rfl,rfl⟩
  obtain ⟨i,j,b,l,r⟩ := label_block_exists t c hp
  exact ⟨L i,R j,⟨i,j,b,rfl,rfl⟩,f.left_le l hp,f.right_le r b.last⟩

theorem overlapping_labels (g : CutLabels k t L R H c) (hk : 2≤k)
    (b : LabelBlock t c i j) (e : LabelBlock t c u v)
    (meet : L u<R j) (le : c i≤c u) : c u+2 ≤ c i+k := by
  by_cases eq : c i=c u
  · omega
  have := b.same
  have mid : j<u := by
    by_cases h : u≤j
    · have := g.mono _ _ h b.last
      omega
    omega
  have := e.order
  have := e.last
  have := g.close _ _ (Nat.le_of_lt mid) (by omega) meet
  omega

theorem hull_depth (g : CutLabels k t L R H c) (hk : 2≤k) :
    DepthBelow k (Hulls t L R c) := by
  intro p xs nd belongs
  by_cases empty : xs=[]
  · simp [empty]; omega
  have key (u : Nat) : ∃ x, u ∈ xs → ∃ i j, LabelBlock t c i j ∧
      u=L i ∧ L i<p ∧ p≤R j ∧ c i=x := by
    by_cases mem : u ∈ xs
    · obtain ⟨_,⟨i,j,b,rfl,rfl⟩,lo,hi⟩ := belongs u mem
      exact ⟨c i,fun _ => ⟨i,j,b,rfl,lo,hi,rfl⟩⟩
    exact ⟨0,fun h => False.elim (mem h)⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice key
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil xs empty
  let P z := ∃ i, i ∈ xs ∧ f i=z
  obtain ⟨z,⟨u,hu,eq⟩,lowest⟩ := least_witness P (f y) ⟨y,hy,rfl⟩
  obtain ⟨i,j,b,_,_,hi,first⟩ := hf _ hu
  have low (v : Nat) (hv : v ∈ xs) : z ≤ f v := by
    have : ¬ f v<z := fun lt => lowest _ lt ⟨v,hv,rfl⟩
    omega
  let rank v := f v-z
  have inj : (xs.map rank).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro s r hs hr ne same
    obtain ⟨s₁,s₂,bs,sl,_,_,se⟩ := hf _ hs
    obtain ⟨r₁,r₂,br,rl,_,_,re⟩ := hf _ hr
    have := low s hs
    have := low r hr
    unfold rank at same
    have l := (bs.unique br (by omega)).1
    exact ne (by rw [sl,rl,l])
  have sub : xs.map rank ⊆ List.range (k-1) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨s,r,e,_,lo,_,last⟩ := hf _ hv
    have := low v hv
    have := overlapping_labels g hk b e (by omega) (by omega)
    apply List.mem_range.mpr
    unfold rank
    omega
  have le := nodup_le_of_subset inj sub
  rw [List.length_map,List.length_range] at le
  omega

/-- Partial interval data reduce exactly to integer difference constraints. -/
theorem interval_labels_iff (ha : Rainbow a 0 k) (hk : 2≤k)
    (f : OrderedFailures k n t L R) (valid : ∀ i j, H i j → i+k≤j ∧ j≤n) :
    (∃ w : Word α, Consistent H (FailureData t L R) w) ↔
      ∃ c, CutLabels k t L R H c := by
  have ok (i j : Nat) (e : H i j ∨ FailureData t L R i j) : i+k≤j ∧ j≤n := by
    rcases e with yes|⟨r,hr,rfl,rfl⟩
    · exact valid _ _ yes
    exact f.bounds _ hr
  rw [partial_coverage_iff ha hk ok]
  constructor
  · rintro ⟨Z,hz,depth,data⟩
    exact cut_labels_necessary f hz depth data
  rintro ⟨c,g⟩
  exact ⟨_,hull_antichain f g,hull_depth g hk,hull_data f g⟩

#print axioms LabelBlock.unique
#print axioms label_block_exists
#print axioms hull_antichain
#print axioms hull_data
#print axioms overlapping_labels
#print axioms hull_depth
#print axioms interval_labels_iff
end RainbowWindow
