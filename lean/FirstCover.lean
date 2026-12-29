import BuildSlots

/-!
Inverse first-cover arrays on a fixed ambient alphabet. Cuts are zero-based.
The sentinel n+1 stands for a missing jump. A cutoff of k keeps just the
long maximal failures, whereas cutoff 0 gives the full arc frontier.
-/
namespace RainbowWindow
variable {α : Type} {a w : Word α} {A : Nat → Nat} {n k d i j h r : Nat}
  {L R : Word Nat}

/-- Specifying the first positive endpoint at every start, including n. -/
def FirstCovers (n : Nat) (A : Nat → Nat) (w : Word α) : Prop :=
  (∀ i, i≤n → A i≤n+1) ∧
  ∀ i j, i≤j → j≤n → (OntoInterval w i j ↔ A i≤j)

structure JumpShape (k n : Nat) (A : Nat → Nat) : Prop where
  limit : ∀ i, i≤n → A i≤n+1
  width : ∀ i, i≤n → A i=n+1 ∨ i+k≤A i
  mono : ∀ i j, i≤j → j≤n → A i≤A j

/-- Retain the first start of each plateau if its last failed interval
has length at least d. -/
def Frontier (d n : Nat) (A : Nat → Nat) (i j : Nat) : Prop :=
  i+d≤j ∧ j≤n ∧ j+1=A i ∧ (i=0 ∨ A (i-1)<A i)

theorem onto_width (ha : Rainbow a 0 k) (le : i≤j) (e : OntoInterval w i j) :
    i+k≤j := by
  have h : Covers (j-i) i w := by
    unfold Covers
    rw [show i+(j-i)=j by omega]
    exact e
  have := covers_length ha h
  omega

theorem FirstCovers.shape (q : FirstCovers n A w) (ha : Rainbow a 0 k) :
    JumpShape k n A := by
  have width (s : Nat) (hs : s≤n) : A s=n+1 ∨ s+k≤A s := by
    have := q.1 s hs
    by_cases inf : A s=n+1
    · exact .inl inf
    right
    have lt : s<A s := by
      by_cases bad : A s≤s
      · have e := (q.2 s s (Nat.le_refl _) hs).mpr bad
        obtain ⟨p,lo,hi,_⟩ := e (a 0)
        omega
      omega
    exact onto_width ha (by omega) ((q.2 s (A s) (by omega) (by omega)).mpr (Nat.le_refl _))
  refine ⟨q.1,width,?_⟩
  intro s t le ht
  have := q.1 s (by omega)
  have := q.1 t ht
  by_cases inf : A t=n+1
  · omega
  have := width t ht
  have seen := (q.2 t (A t) (by omega) (by omega)).mpr (Nat.le_refl _)
  apply (q.2 s (A t) (by omega) (by omega)).mp
  intro x
  obtain ⟨p,lo,hi,e⟩ := seen x
  exact ⟨p,by omega,hi,e⟩

theorem JumpShape.chain (q : JumpShape k n A) (d : Nat) :
    Antichain d n (Frontier d n A) := by
  refine ⟨fun e => ⟨e.1,e.2.1⟩,?_⟩
  rintro u v s t ⟨lo,hi,eq,first⟩ ⟨_,_,eq',_⟩ l r
  by_cases lt : s<u
  · have := q.mono s (u-1) (by omega) (by omega)
    omega
  have e : s=u := by omega
  subst s
  exact ⟨rfl,by omega⟩

theorem JumpShape.failed (q : JumpShape k n A) (len : i+d≤j) (last : j≤n) :
    InBad (Frontier d n A) i j ↔ j<A i := by
  constructor
  · rintro ⟨s,t,⟨_,_,eq,_⟩,l,r'⟩
    have := q.mono s i l (by omega)
    omega
  intro lt
  obtain ⟨s,eq,first⟩ := least_witness (fun x => A x=A i) i rfl
  have le : s≤i := by
    by_cases gt : i<s
    · exact False.elim (first i gt rfl)
    omega
  have := q.limit i (by omega)
  refine ⟨s,A i-1,⟨by omega,by omega,by omega,?_⟩,le,by omega⟩
  by_cases zero : s=0
  · exact .inl zero
  have := q.mono (s-1) s (by omega) (by omega)
  have ne : A (s-1)≠A i := first (s-1) (by omega)
  right
  omega

theorem JumpShape.record (q : JumpShape k n A) (ha : Rainbow a 0 k) (hd : d≤k) :
    FirstCovers n A w ↔ FullRecord d n (Frontier d n A) w := by
  constructor
  · intro e i j len last
    rw [q.failed len last,Nat.not_lt]
    exact e.2 i j (by omega) last
  intro e
  refine ⟨q.limit,?_⟩
  intro i j le last
  by_cases len : i+d≤j
  · have g := e i j len last
    rw [q.failed len last,Nat.not_lt] at g
    exact g
  have := q.width i (by omega)
  exact ⟨fun hit => by have := onto_width ha le hit; omega,fun low => by omega⟩

/-- A complete test on the raw array, including the range and order checks. -/
theorem first_cover_iff (ha : Rainbow a 0 k) (hk : 2≤k) :
    (∃ w : Word α, FirstCovers n A w) ↔
      JumpShape k n A ∧ DepthBelow k (Frontier k n A) := by
  constructor
  · rintro ⟨w,e⟩
    have q := e.shape ha
    exact ⟨q,interval_necessary ha (q.chain k) ((q.record ha (Nat.le_refl k)).mp e)⟩
  rintro ⟨q,b⟩
  obtain ⟨w,e⟩ := interval_sufficient ha hk (q.chain k) b
  exact ⟨w,(q.record ha (Nat.le_refl k)).mpr e⟩

#print axioms onto_width
#print axioms FirstCovers.shape
#print axioms JumpShape.chain
#print axioms JumpShape.failed
#print axioms JumpShape.record
#print axioms first_cover_iff
end RainbowWindow
