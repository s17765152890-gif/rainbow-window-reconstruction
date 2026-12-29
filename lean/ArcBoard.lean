import ArcCounting

/-!
The matrix of remaining source and destination slots is monotone.
Its two ordered vertex lists may contain repeated boundary symbols.
Only edges with two real endpoints identify the represented partition.
-/
namespace RainbowWindow
variable {m i j s r h : Nat} {M Z : Diagram} {p L R : Word Nat}

/-- On a square board, opposite allowed corners running from upper right
to lower left force the entire intervening rectangle. -/
def Rectangles (m : Nat) (M : Diagram) : Prop :=
  ∀ i j x y, i≤j → j<m → x≤y → y<m → M i y → M j x →
    ∀ u v, i≤u → u≤j → x≤v → v≤y → M u v

def SortedSlots (m : Nat) (L : Word Nat) : Prop :=
  ∀ i j, i≤j → j<m → L i≤L j

def arcBoard (Z : Diagram) (L R : Word Nat) (i j : Nat) :=
  L i≤R j ∧ InBad Z (L i) (R j)

theorem arc_rectangles (hl : SortedSlots m L) (hr : SortedSlots m R) :
    Rectangles m (arcBoard Z L R) := by
  rintro i j x y _ hj _ hy ⟨_,a,b,z,left,right⟩ ⟨xy,_⟩ u v iu uj xv vy
  have := hl i u iu (by omega)
  have := hl u j uj hj
  have := hr x v xv (by omega)
  have := hr v y vy hy
  exact ⟨by omega,a,b,z,by omega,by omega⟩

structure BoardMatch (m : Nat) (M : Diagram) (p : Word Nat) : Prop where
  below : ∀ i, i<m → p i<m
  inj : ∀ i j, i<m → j<m → p i=p j → i=j
  edge : ∀ i, i<m → M i (p i)

theorem counts_indices (m : Nat) : Counts (fun i => i<m) m :=
  ⟨List.range m,List.nodup_range,fun _ => List.mem_range,List.length_range⟩

theorem BoardMatch.onto (g : BoardMatch m M p) (j : Nat) (lt : j<m) :
    ∃ i, i<m ∧ p i=j :=
  ((counts_indices m).embedding (counts_indices m) p g.below g.inj).2.mp rfl j lt

/-- A permutation entering a subset has to leave it as well. -/
theorem BoardMatch.exit (g : BoardMatch m M p) (Q : Nat → Prop)
    (sub : ∀ i, Q i → i<m) (hi : i<m) (out : ¬ Q i) (inside : Q (p i)) :
    ∃ j, Q j ∧ ¬ Q (p j) := by
  apply Classical.byContradiction
  intro no
  have stay : ∀ j, Q j → Q (p j) :=
    fun j q => Classical.byContradiction (fun h => no ⟨j,q,h⟩)
  have c := (counts_indices m).restrict sub
  have onto := (c.embedding c p stay
    (fun x y q u => g.inj x y (sub _ q) (sub _ u))).2.mp rfl
  obtain ⟨j,q,eq⟩ := onto _ inside
  exact out (g.inj j i (sub _ q) hi eq ▸ q)

/-- Every cut crossed by a matching allows both adjacent off-diagonal cells. -/
theorem crossed_cut (rect : Rectangles m M) (g : BoardMatch m M p) (hi : i<m)
    (cross : (i<s ∧ s≤p i) ∨ (p i<s ∧ s≤i)) :
    M (s-1) s ∧ M s (s-1) := by
  have ip := g.below i hi
  have pair : ∃ u v, u<s ∧ s≤p u ∧ s≤v ∧ p v<s ∧ v<m := by
    rcases cross with ⟨lt,ge⟩|⟨lt,ge⟩
    · obtain ⟨v,⟨a,b⟩,no⟩ := g.exit (fun t => s≤t ∧ t<m) (fun _ h => h.2)
        hi (by simp; omega) ⟨ge,ip⟩
      have := g.below _ b
      exact ⟨i,v,lt,ge,a,by simp only [not_and] at no; omega,b⟩
    obtain ⟨u,a,no⟩ := g.exit (fun t => t<s) (by intro; omega) hi (by omega) lt
    exact ⟨u,i,a,by omega,ge,lt,hi⟩
  obtain ⟨u,v,ul,up,vl,vp,vm⟩ := pair
  have b := rect u v (p v) (p u) (by omega) vm (by omega) (g.below u (by omega))
    (g.edge u (by omega)) (g.edge v vm)
  exact ⟨b _ _ (by omega) (by omega) (by omega) (by omega),
    b _ _ (by omega) (by omega) (by omega) (by omega)⟩

/-- Diagonal criterion for monotone bipartite graphs. -/
theorem matching_diagonal (rect : Rectangles m M) :
    (∃ p, BoardMatch m M p) ↔ ∀ i, i<m → M i i := by
  constructor
  · rintro ⟨p,g⟩ i hi
    have ip := g.below i hi
    by_cases lo : p i<i
    · obtain ⟨u,lt,no⟩ := g.exit (fun t => t<i) (by intro; omega) hi (by omega) lo
      exact rect u i (p i) (p u) (by omega) hi (by omega) (g.below u (by omega))
        (g.edge u (by omega)) (g.edge i hi) i i (by omega) (by omega) (by omega) (by omega)
    by_cases high : i<p i
    · obtain ⟨v,⟨lt,vm⟩,no⟩ := g.exit (fun t => i<t ∧ t<m) (fun _ h => h.2)
        hi (by simp) ⟨high,ip⟩
      have := g.below v vm
      have low : p v≤i := by
        by_cases h : i<p v
        · exact False.elim (no ⟨h,by omega⟩)
        omega
      exact rect i v (p v) (p i) (by omega) vm (by omega) ip
        (g.edge i hi) (g.edge v vm) i i (by omega) (by omega) (by omega) (by omega)
    simpa only [show p i=i by omega] using g.edge i hi
  intro diag
  exact ⟨id,fun _ h => h,fun _ _ _ _ e => e,diag⟩

theorem adjacent_matching (diag : ∀ i, i<m → M i i)
    (pos : 0<s) (lt : s<m) (cells : M (s-1) s ∧ M s (s-1)) :
    BoardMatch m M (exchange (s-1) s) := by
  refine ⟨?_,fun _ _ _ _ => (exchange_bij _ _).1 _ _,?_⟩
  · intro i hi
    by_cases a : i=s-1
    · rw [a,exchange_left]; exact lt
    by_cases b : i=s
    · rw [b,exchange_right]; omega
    simpa [exchange,a,b] using hi
  intro i hi
  by_cases a : i=s-1
  · rw [a,exchange_left]; exact cells.1
  by_cases b : i=s
  · rw [b,exchange_right]; exact cells.2
  simpa [exchange,a,b] using diag i hi

/-- The first h rows and last h columns are copies of boundary symbols.
The relevant part of a permutation has row >= h and column < r. -/
def SameInterior (h r : Nat) (p q : Word Nat) :=
  ∀ i j, h≤i → i<r+h → j<r → (p i=j ↔ q i=j)

def FixedInterior (h r : Nat) (M : Diagram) :=
  ∀ p q, BoardMatch (r+h) M p → BoardMatch (r+h) M q → SameInterior h r p q

theorem fixed_interior_iff (rect : Rectangles (r+h) M) (hp : 0<h) (le : h≤r)
    (some : ∃ p, BoardMatch (r+h) M p) :
    FixedInterior h r M ↔
      ∀ s, h≤s → s≤r → ¬ (M (s-1) s ∧ M s (s-1)) := by
  have diag := (matching_diagonal rect).mp some
  constructor
  · intro fixed s low up cells
    have first : BoardMatch (r+h) M id := ⟨fun _ h => h,fun _ _ _ _ e => e,diag⟩
    have other := adjacent_matching diag (by omega : 0<s) (by omega) cells
    have eq := (fixed _ _ first other s (s-1) low (by omega) (by omega)).mpr
      (exchange_right (s-1) s)
    change s=s-1 at eq
    omega
  intro no
  have core (p : Word Nat) (g : BoardMatch (r+h) M p) : SameInterior h r p id := by
    intro i j lo hi hj
    change p i=j ↔ i=j
    have eq (small : i<r ∨ p i<r) : p i=i := by
      by_cases left : p i<i
      · have cross : p i < min i r ∧ min i r ≤ i := by omega
        exact False.elim (no (min i r) (by omega) (by omega)
          (crossed_cut rect g hi (.inr cross)))
      by_cases right : i<p i
      · exact False.elim (no (i+1) (by omega) (by omega)
          (crossed_cut rect g hi (.inl ⟨by omega,by omega⟩)))
      omega
    constructor
    · intro e
      exact (eq (by omega)).symm.trans e
    intro e
    exact (eq (by omega)).trans e
  intro p q g f i j lo hi hj
  exact (core _ g i j lo hi hj).trans (core _ f i j lo hi hj).symm

#print axioms arc_rectangles
#print axioms counts_indices
#print axioms BoardMatch.onto
#print axioms BoardMatch.exit
#print axioms crossed_cut
#print axioms matching_diagonal
#print axioms adjacent_matching
#print axioms fixed_interior_iff
end RainbowWindow
