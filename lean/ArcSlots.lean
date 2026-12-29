import ArcBoard

namespace RainbowWindow
variable {n h r i j x y : Nat} {Z E : Diagram} {L R p : Word Nat}

/-- The full record is given by all maximal negative intervals, including
the short ones. There are h+1 letters. Remove one copy of each forced arc
from the row and column lists. The h boundary copies remain at each end. -/
structure Slots (n h r : Nat) (Z : Diagram) (L R : Word Nat) : Prop where
  chain : Antichain 0 n Z
  front : ∃ y, Z 0 y
  back : ∃ x, Z x n
  positive : ¬ Z 0 n
  left_sorted : SortedSlots (r+h) L
  right_sorted : SortedSlots (r+h) R
  lb : ∀ i, i<r+h → L i≤n
  rb : ∀ j, j<r+h → R j≤n
  zero : ∀ i, i<r+h → (L i=0 ↔ i<h)
  last : ∀ j, j<r+h → (R j=n ↔ r≤j)
  left_free : ∀ i, i<r+h → 0<L i → ∀ y, ¬ Z (L i) y
  right_free : ∀ j, j<r+h → R j<n → ∀ x, ¬ Z x (R j)
  left_all : ∀ x, 0<x → x≤n → (∀ y, ¬ Z x y) → ∃ i, i<r+h ∧ L i=x
  right_all : ∀ y, y<n → (∀ x, ¬ Z x y) → ∃ j, j<r+h ∧ R j=y
  linj : ∀ i j, i<r+h → j<r+h → 0<L i → L i=L j → i=j
  rinj : ∀ i j, i<r+h → j<r+h → R i<n → R i=R j → i=j

/-- A permutation on a finite board, with one fixed extension. -/
def MatrixPermutation (m : Nat) (M : Diagram) (p : Word Nat) : Prop :=
  Padded 0 m p ∧ BoardMatch m M p

def Project (Z : Diagram) (L R : Word Nat) (m : Nat) (p : Word Nat) : Diagram :=
  fun x y => Z x y ∨ ∃ i, i<m ∧ L i=x ∧ R (p i)=y

def Residue (Z E : Diagram) (x y : Nat) : Prop := E x y ∧ ¬ Z x y

theorem Slots.rect (s : Slots n h r Z L R) : Rectangles (r+h) (arcBoard Z L R) :=
  arc_rectangles s.left_sorted s.right_sorted

theorem Slots.excludes (s : Slots n h r Z L R) (b : InBad Z 0 n) : False := by
  obtain ⟨x,y,z,l,u⟩ := b
  have := (s.chain.bounds z).2
  exact s.positive (by rwa [show 0=x by omega,show n=y by omega])

theorem Slots.real_col (s : Slots n h r Z L R) (hj : j<r+h)
    (z : L i=0) (e : arcBoard Z L R i j) : R j<n := by
  have le := s.rb _ hj
  by_cases yn : R j=n
  · exact False.elim (s.excludes (by simpa only [z,yn] using e.2))
  omega

theorem Slots.real_row (s : Slots n h r Z L R)
    (t : R j=n) (e : arcBoard Z L R i j) : 0<L i := by
  by_cases z : L i=0
  · exact False.elim (s.excludes (by simpa only [z,t] using e.2))
  omega

theorem Slots.free_edge (s : Slots n h r Z L R) (hi : i<r+h) (hj : j<r+h)
    (e : arcBoard Z L R i j) : ¬ Z (L i) (R j) := by
  by_cases z : L i=0
  · exact s.right_free _ hj (s.real_col hj z e) _
  exact s.left_free _ hi (by omega) _

theorem project_cover
    (g : BoardMatch (r+h) (arcBoard Z L R) p) : ArcCover Z (Project Z L R (r+h) p) := by
  refine ⟨fun _ _ z => .inl z,?_⟩
  rintro x y (z|⟨i,lt,rfl,rfl⟩)
  · exact ⟨x,y,z,by omega,by omega⟩
  exact (g.edge i lt).2

theorem Slots.residue_iff (s : Slots n h r Z L R)
    (g : BoardMatch (r+h) (arcBoard Z L R) p) :
    Residue Z (Project Z L R (r+h) p) x y ↔
      ∃ i, i<r+h ∧ L i=x ∧ R (p i)=y := by
  constructor
  · rintro ⟨e,no⟩
    exact e.resolve_left no
  rintro ⟨i,lt,rfl,rfl⟩
  exact ⟨.inr ⟨i,lt,rfl,rfl⟩,s.free_edge lt (g.below _ lt) (g.edge _ lt)⟩

theorem Slots.project_root (s : Slots n h r Z L R)
    (g : BoardMatch (r+h) (arcBoard Z L R) p) :
    Counts (Project Z L R (r+h) p 0) (h+1) := by
  obtain ⟨t,b⟩ := s.front
  have rt : Counts (Z 0) 1 := counts_single t b (fun _ e => s.chain.right e b)
  have sub : Counts (Residue Z (Project Z L R (r+h) p) 0) h := by
    apply (counts_indices h).transport (fun i => R (p i))
    · intro i hi
      exact (s.residue_iff g).mpr
        ⟨i,by omega,(s.zero _ (by omega)).mpr hi,rfl⟩
    · intro i j hi hj eq
      have a := g.below i (by omega)
      have b' := g.below j (by omega)
      have col := s.real_col a ((s.zero i (by omega)).mpr hi) (g.edge i (by omega))
      exact g.inj i j (by omega) (by omega) (s.rinj _ _ a b' col eq)
    intro y e
    obtain ⟨i,lt,zero,eq⟩ := (s.residue_iff g).mp e
    exact ⟨i,(s.zero _ lt).mp zero,eq⟩
  apply (sub.union rt (fun _ e => e.2)).congr
  intro y
  constructor
  · exact fun e => e.elim And.left Or.inl
  intro e
  exact (Classical.em (Z 0 y)).elim Or.inr (fun no => Or.inl ⟨e,no⟩)

theorem Slots.project_graph (s : Slots n h r Z L R)
    (g : BoardMatch (r+h) (arcBoard Z L R) p) :
    ArcGraph n (h+1) (Project Z L R (r+h) p) := by
  refine ⟨?_,fun e => s.excludes ((project_cover g).2 _ _ e),?_,?_,?_,?_,s.project_root g⟩
  · rintro x y (z|⟨i,lt,rfl,rfl⟩)
    · exact s.chain.bounds z
    exact ⟨(g.edge _ lt).1,s.rb _ (g.below _ lt)⟩
  · intro y lt
    by_cases f : ∃ x, Z x y
    · obtain ⟨x,z⟩ := f
      exact ⟨x,.inl z⟩
    obtain ⟨j,hj,eq⟩ := s.right_all y lt (fun x e => f ⟨x,e⟩)
    obtain ⟨i,hi,v⟩ := g.onto j hj
    exact ⟨L i,.inr ⟨i,hi,rfl,by rwa [v]⟩⟩
  · rintro x t y (e|⟨i,hi,rfl,rfl⟩) f lt
    · rcases f with z|⟨j,hj,rfl,rfl⟩
      · exact s.chain.left e z
      exact False.elim (s.right_free _ (g.below _ hj) lt x e)
    rcases f with z|⟨j,hj,rfl,eq⟩
    · exact False.elim (s.right_free _ (g.below _ hi) lt _ z)
    have same := s.rinj _ _ (g.below _ hi) (g.below _ hj) lt eq.symm
    exact congrArg L (g.inj _ _ hi hj same)
  · intro x pos last
    by_cases f : ∃ y, Z x y
    · obtain ⟨y,z⟩ := f
      exact ⟨y,.inl z⟩
    obtain ⟨i,hi,eq⟩ := s.left_all x pos last (fun y e => f ⟨y,e⟩)
    exact ⟨R (p i),.inr ⟨i,hi,eq,rfl⟩⟩
  rintro x y t (e|⟨i,hi,rfl,rfl⟩) f pos
  · rcases f with z|⟨j,hj,rfl,rfl⟩
    · exact s.chain.right e z
    exact False.elim (s.left_free _ hj pos y e)
  rcases f with z|⟨j,hj,eq,rfl⟩
  · exact False.elim (s.left_free _ hi pos _ z)
  exact congrArg (fun u => R (p u)) (s.linj _ _ hi hj pos eq.symm)

#print axioms Slots.rect
#print axioms Slots.excludes
#print axioms Slots.real_col
#print axioms Slots.real_row
#print axioms Slots.free_edge
#print axioms project_cover
#print axioms Slots.residue_iff
#print axioms Slots.project_root
#print axioms Slots.project_graph
end RainbowWindow
