import FirstCover

/-!
A common frontier works for every ambient alphabet size. Its maximum
point depth is the strict lower bound, the shortest jump the upper bound.
-/
namespace RainbowWindow
variable {α : Type} {a : Word α} {A : Nat → Nat} {n k d l : Nat} {Z : Diagram}

theorem DepthBelow.weaken (h : DepthBelow d Z) (le : d≤k) : DepthBelow k Z := by
  intro p xs nd sub
  exact Nat.lt_of_lt_of_le (h p xs nd sub) le

theorem first_cover_full_iff (ha : Rainbow a 0 k) (hk : 2≤k) :
    (∃ w : Word α, FirstCovers n A w) ↔
      JumpShape k n A ∧ DepthBelow k (Frontier 0 n A) := by
  constructor
  · rintro ⟨w,e⟩
    have q := e.shape ha
    exact ⟨q,interval_necessary ha (q.chain 0) ((q.record ha (Nat.zero_le k)).mp e)⟩
  rintro ⟨q,b⟩
  apply (first_cover_iff ha hk).mpr
  refine ⟨q,?_⟩
  intro p xs nd sub
  apply b p xs nd
  intro u mem
  obtain ⟨v,⟨len,rest⟩,lo,hi⟩ := sub u mem
  exact ⟨v,⟨by omega,rest⟩,lo,hi⟩

def MaxDepth (Z : Diagram) (d : Nat) := DepthBelow (d+1) Z ∧ ¬ DepthBelow d Z

def MinWidth (n : Nat) (A : Nat → Nat) (l : Nat) :=
  (∃ i, i≤n ∧ A i≤n ∧ A i=i+l) ∧ ∀ i, i≤n → A i≤n → i+l≤A i

theorem frontier_max_depth (n : Nat) (A : Nat → Nat) :
    ∃ d, MaxDepth (Frontier 0 n A) d := by
  have top : DepthBelow (n+1) (Frontier 0 n A) := by
    intro p xs nd sub
    have incl : xs ⊆ List.range n := by
      intro u mem
      obtain ⟨v,e,lo,hi⟩ := sub u mem
      have := e.2.1
      exact List.mem_range.mpr (by omega)
    have := nodup_le_of_subset nd incl
    rw [List.length_range] at this
    omega
  obtain ⟨m,bd,least⟩ := least_witness (fun t => DepthBelow t (Frontier 0 n A)) _ top
  have pos : 0<m := bd 0 [] List.nodup_nil (by simp)
  refine ⟨m-1,?_,least _ (by omega)⟩
  rwa [show m-1+1=m by omega]

theorem JumpShape.min_width (q : JumpShape 1 n A) (hit : A 0≤n) :
    ∃ l, MinWidth n A l := by
  let P l := ∃ i, i≤n ∧ A i≤n ∧ A i=i+l
  obtain ⟨l,e,least⟩ := least_witness P (A 0) ⟨0,Nat.zero_le _,hit,by omega⟩
  refine ⟨l,e,?_⟩
  intro i hi finite
  have := q.width i hi
  have low : ¬ A i-i<l := fun lt => least _ lt ⟨i,hi,finite,by omega⟩
  omega

theorem fin_alphabet (hk : 2≤k) : ∃ a : Word (Fin k), Rainbow a 0 k := by
  refine ⟨fun i => ⟨i%k,Nat.mod_lt i (by omega)⟩,?_,?_⟩
  · intro x
    refine ⟨x.val,Nat.zero_le _,x.isLt,Fin.ext ?_⟩
    exact Nat.mod_eq_of_lt x.isLt
  intro i j _ hi _ hj same
  have eq : i%k=j%k := congrArg Fin.val same
  rwa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at eq

theorem spectrum_bounds (q : JumpShape 1 n A) (depth : MaxDepth (Frontier 0 n A) d)
    (width : MinWidth n A l) (hk : 2≤k) :
    (∃ w : Word (Fin k), FirstCovers n A w) ↔ d<k ∧ k≤l := by
  obtain ⟨a,ha⟩ := fin_alphabet hk
  rw [first_cover_full_iff ha hk]
  constructor
  · rintro ⟨shape,b⟩
    obtain ⟨i,hi,last,eq⟩ := width.1
    have := shape.width i hi
    exact ⟨Nat.lt_of_not_ge (fun le => depth.2 (b.weaken le)),by omega⟩
  rintro ⟨lt,le⟩
  refine ⟨⟨q.limit,?_,q.mono⟩,depth.1.weaken lt⟩
  intro i hi
  have := q.limit i hi
  by_cases last : A i≤n
  · have := width.2 i hi last
    omega
  omega

/-- The entire spectrum of a fixed array with at least one finite jump.
The bounds refer to the same array and the same frontier for all k. -/
theorem alphabet_spectrum (q : JumpShape 1 n A) (hit : A 0≤n) :
    ∃ d l, MaxDepth (Frontier 0 n A) d ∧ MinWidth n A l ∧
      ∀ k, 2≤k → ((∃ w : Word (Fin k), FirstCovers n A w) ↔ d<k ∧ k≤l) := by
  obtain ⟨d,e⟩ := frontier_max_depth n A
  obtain ⟨l,g⟩ := q.min_width hit
  exact ⟨d,l,e,g,fun _ hk => spectrum_bounds q e g hk⟩

#print axioms DepthBelow.weaken
#print axioms first_cover_full_iff
#print axioms frontier_max_depth
#print axioms JumpShape.min_width
#print axioms fin_alphabet
#print axioms spectrum_bounds
#print axioms alphabet_spectrum
end RainbowWindow
