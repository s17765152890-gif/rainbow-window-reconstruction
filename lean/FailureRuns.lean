import BinaryCoverage

/-!
The word used for the construction has a dummy at coordinate zero.
An actual test j sees its positions j+1,...,j+m. A failed run
beginning at a reserves the colour at a throughout its test windows.
-/
namespace RainbowWindow
variable {α : Type} {S : Nat → Prop} {k m d i j a b p q : Nat}

/-- Test j is in the run of failures starting at a. -/
def FailureRun (S : Nat → Prop) (a j : Nat) :=
  a ≤ j ∧ (a=0 ∨ S (a-1)) ∧ ∀ i, a ≤ i → i ≤ j → ¬ S i

theorem failure_has_start (h : ¬ S j) : ∃ a, FailureRun S a j := by
  induction j with
  | zero => exact ⟨0,by omega,Or.inl rfl,fun i _ l => by rwa [show i=0 by omega]⟩
  | succ j ih =>
    by_cases v : S j
    · exact ⟨j+1,by omega,Or.inr v,fun i l r => by rwa [show i=j+1 by omega]⟩
    obtain ⟨a,le,prev,no⟩ := ih v
    refine ⟨a,by omega,prev,?_⟩
    intro i l r
    by_cases e : i = j+1
    · rwa [e]
    exact no i l (by omega)

theorem FailureRun.gap (h : FailureRun S a i) (g : FailureRun S b j) (lt : a<b) :
    i+1 < b ∧ S (b-1) := by
  have hit := g.2.1.resolve_left (by omega)
  have ne : ¬ b-1 ≤ i := fun le => h.2.2 _ (by omega) le hit
  exact ⟨by omega,hit⟩

theorem FailureRun.unique (h : FailureRun S a j) (g : FailureRun S b j) : a=b := by
  have ha := h.1
  have hb := g.1
  by_cases lt : a<b
  · have := (h.gap g lt).1
    omega
  by_cases gt : b<a
  · have := (g.gap h gt).1
    omega
  omega

/-- The run starting at a has a failed window containing position p. -/
def Held (m d : Nat) (S : Nat → Prop) (p a : Nat) :=
  ∃ j, j ≤ d ∧ FailureRun S a j ∧ j < p ∧ p ≤ j+m

def Release (m d : Nat) (S : Nat → Prop) (p a : Nat) :=
  Held m d S (p-1) a ∧ ¬ Held m d S p a

/-- Fewer than k distinct failure runs meet each block of m tests,
clipped to the observed range. -/
def SparseRuns (k m d : Nat) (S : Nat → Prop) :=
  ∀ p (xs : List Nat), xs.Nodup → (∀ a, a ∈ xs → Held m d S p a) → xs.length < k

theorem Held.before (h : Held m d S p a) : a < p := by
  obtain ⟨j,_,r,lt,_⟩ := h
  exact Nat.lt_of_le_of_lt r.1 lt

theorem Held.between (h : Held m d S p a) (lo : a < q) (hi : q ≤ p) :
    Held m d S q a := by
  obtain ⟨j,hj,r,lt,le⟩ := h
  by_cases e : j < q
  · exact ⟨j,hj,r,e,by omega⟩
  exact ⟨q-1,by omega,⟨by omega,r.2.1,fun i l u => r.2.2 _ l (by omega)⟩,
    by omega,by omega⟩

theorem Release.last (h : Release m d S p a) :
    ∃ j, FailureRun S a j ∧ p = j+m+1 := by
  obtain ⟨⟨j,hj,r,lt,le⟩,abs⟩ := h
  have ne : ¬ p ≤ j+m := fun e => abs ⟨j,hj,r,by omega,e⟩
  exact ⟨j,r,by omega⟩

theorem Release.unique (h : Release m d S p a) (g : Release m d S p b) : a=b := by
  obtain ⟨i,r,e⟩ := h.last
  obtain ⟨j,s,f⟩ := g.last
  exact r.unique (by rwa [show i=j by omega])

theorem released_by (h : Held m d S p a) (le : p ≤ q) (abs : ¬ Held m d S q a) :
    ∃ i, p < i ∧ i ≤ q ∧ Release m d S i a := by
  induction q with
  | zero => have := h.before; omega
  | succ q ih =>
    by_cases e : Held m d S q a
    · by_cases eq : p=q+1
      · exact False.elim (abs (eq ▸ h))
      exact ⟨q+1,by omega,by omega,e,abs⟩
    have ne : p ≠ q+1 := fun eq => abs (eq ▸ h)
    obtain ⟨i,l,u,r⟩ := ih (by omega) e
    exact ⟨i,l,by omega,r⟩

theorem held_list (m d : Nat) (S : Nat → Prop) (p : Nat) :
    ∃ xs : List Nat, xs.Nodup ∧ ∀ a, a ∈ xs ↔ Held m d S p a := by
  classical
  let xs := (List.range p).filter (fun a => decide (Held m d S p a))
  refine ⟨xs,List.nodup_range.sublist List.filter_sublist,?_⟩
  intro a
  simp only [xs,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨h.before,h⟩⟩

#print axioms failure_has_start
#print axioms FailureRun.gap
#print axioms FailureRun.unique
#print axioms Held.before
#print axioms Held.between
#print axioms Release.last
#print axioms Release.unique
#print axioms released_by
#print axioms held_list
end RainbowWindow
