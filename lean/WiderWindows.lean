import CoverWindows

namespace RainbowWindow
variable {α : Type} {a w : Word α} {k m d : Nat}

/-- In a rigid word the first two letters would each have to occur just
once in the first window. Either repeated letter could otherwise be
replaced by a third color already present in the suffix of that window. -/
theorem first_two_unique (ha : Rainbow a 0 k) (hk : 3 ≤ k) (hm : k < m)
    (rig : CoverRigid w m d) :
    ∀ p q, p ≤ 1 → p < q → q < m → w p ≠ w q := by
  have h0 := cover_start ha hk (by omega) rig
  obtain ⟨x,hx,hy⟩ := at_least_three ha hk (w 0) (w 1)
  obtain ⟨i,_,ih,he⟩ := h0 x
  have il : 1 < i := by
    by_cases e : i=0
    · subst i; exact False.elim (hx he.symm)
    by_cases f : i=1
    · subst i; exact False.elim (hy he.symm)
    omega
  intro p q hp hq ql eq
  have forced : x = w p := by
    apply repeated_forced rig hq ql eq
    intro j _ le bad
    obtain ⟨y,miss⟩ := missing_if_bad bad
    exact ⟨y,fun e => miss ⟨i,by omega,by omega,he.trans e⟩,miss⟩
  by_cases g : p=0
  · subst p; exact hx forced
  · exact hy (by rwa [show p=1 by omega] at forced)

def swapFirst (w : Word α) (i : Nat) : α :=
  if i=0 then w 1 else if i=1 then w 0 else w i

/-- If the next letter differs from both leading letters, swapping them
preserves all tests. Only the test at one can see exactly one of them. -/
theorem swapFirst_flags (hm : 2 ≤ m) (h0 : Covers m 0 w)
    (unique : ∀ p q, p ≤ 1 → p < q → q < m → w p ≠ w q)
    (no0 : w 0 ≠ w m) (no1 : w 1 ≠ w m) (j : Nat) :
    Covers m j w ↔ Covers m j (swapFirst w) := by
  by_cases z : j=0
  · subst j
    apply iff_of_true h0
    intro x
    obtain ⟨i,_,hi,he⟩ := h0 x
    by_cases e : i=0
    · subst i; exact ⟨1,by omega,by omega,by simpa [swapFirst] using he⟩
    by_cases g : i=1
    · subst i; exact ⟨0,by omega,by omega,by simpa [swapFirst] using he⟩
    exact ⟨i,by omega,hi,by simpa [swapFirst,e,g] using he⟩
  by_cases o : j=1
  · subst j
    apply iff_of_false
    · intro h
      obtain ⟨i,il,ih,he⟩ := h (w 0)
      by_cases e : i=m
      · subst i; exact no0 he.symm
      exact unique 0 i (by omega) (by omega) (by omega) he.symm
    · intro h
      obtain ⟨i,il,ih,he⟩ := h (w 1)
      by_cases e : i=1
      · subst i
        exact unique 0 1 (by omega) (by omega) (by omega) (by simpa [swapFirst] using he)
      have u : w i = w 1 := by simpa [swapFirst,e,show i≠0 by omega] using he
      by_cases g : i=m
      · subst i; exact no1 u.symm
      exact unique 1 i (by omega) (by omega) (by omega) u.symm
  exact covers_congr (fun i il _ =>
    by simp [swapFirst,show i≠0 by omega,show i≠1 by omega])

/-- A longer covering window can never be rigid when k is at least three. -/
theorem wider_never_rigid (ha : Rainbow a 0 k) (hk : 3 ≤ k) (hm : k < m)
    (w : Word α) (d : Nat) : ¬ CoverRigid w m d := by
  intro rig
  have h0 := cover_start ha hk (by omega) rig
  have only := first_two_unique ha hk hm rig
  obtain ⟨p,q,lt,last,eq⟩ := longer_repeat ha hm w
  have large : 1 < p := by
    by_cases le : p ≤ 1
    · exact False.elim (only _ _ le lt last eq)
    omega
  have no01 := only 0 1 (by omega) (by omega) (by omega)
  have no0 := only 0 p (by omega) (by omega) (by omega)
  have no1 := only 1 p (by omega) (by omega) (by omega)
  -- Position m is seen by every positive window that sees p.
  have incoming : w m = w p := by
    apply repeated_forced rig lt last eq
    intro j _ le bad
    have pos : 0 < j := by
      by_cases e : j=0
      · subst j; exact False.elim (bad h0)
      omega
    obtain ⟨y,hy⟩ := missing_if_bad bad
    exact ⟨y,fun e => hy ⟨m,by omega,by omega,e⟩,hy⟩
  have renamed := rig (swapFirst w) (fun j _ =>
    swapFirst_flags (by omega) h0 only (by rwa [incoming]) (by rwa [incoming]) j)
  -- A global renaming implementing this swap precludes any later copy
  -- of the first letter on the observed interval.
  have absent (i : Nat) (il : 0 < i) (ih : i < d+m) : w i ≠ w 0 := by
    intro he
    by_cases h : i=1
    · subst i; exact no01 he.symm
    have e := (renamed_eq renamed ih (by omega : 0<d+m)).mp he
    have wi : w i = w 1 := by simpa [swapFirst,h,show i≠0 by omega] using e
    exact no01 (he.symm.trans wi)
  -- Recoloring the repeated position by w_1 now keeps every positive
  -- test false. This contradicts its forced color.
  apply no1
  apply repeated_forced rig lt last eq
  intro j hj _ bad
  have pos : 0 < j := by
    by_cases e : j=0
    · subst j; exact False.elim (bad h0)
    omega
  refine ⟨w 0,Ne.symm no01,?_⟩
  rintro ⟨i,il,ih,he⟩
  exact absent i (by omega) (by omega) he

theorem coverRigid_iff (ha : Rainbow a 0 k) (w : Word α) (d : Nat) :
    CoverRigid w k d ↔ ProfileRigid w k d := by
  constructor
  · intro h v hp
    apply h v
    intro j hj
    exact (covers_iff_hit ha rfl).trans ((hp j hj).trans (covers_iff_hit ha rfl).symm)
  · intro h v hp
    apply h v
    intro j hj
    exact (covers_iff_hit ha rfl).symm.trans ((hp j hj).trans (covers_iff_hit ha rfl))

/-- Complete classification for all tested lengths m at least two,
with no hit or endpoint assumed. -/
theorem covering_classification (ha : Rainbow a 0 k) (hk : 3 ≤ k) (hm : 2 ≤ m)
    (w : Word α) (d : Nat) :
    CoverRigid w m d ↔ m=k ∧ ∀ j, j ≤ d → ¬ Hit k j w →
      0 < j ∧ Hit k (j-1) w ∧ j < d ∧ Hit k (j+1) w := by
  have flags : Flags k d (fun j => Hit k j w) w := fun _ _ => Iff.rfl
  have eq := (orbitCount_one_iff ha flags).symm.trans (fibre_one_iff ha hk _ _)
  constructor
  · intro h
    have le := covers_length ha (cover_start ha hk hm h)
    have e : m=k := by
      by_cases gt : k<m
      · exact False.elim (wider_never_rigid ha hk gt w d h)
      omega
    subst m
    exact ⟨rfl,eq.mp ((coverRigid_iff ha w d).mp h)⟩
  · rintro ⟨rfl,short⟩
    exact (coverRigid_iff ha w d).mpr (eq.mpr short)

#print axioms first_two_unique
#print axioms swapFirst_flags
#print axioms wider_never_rigid
#print axioms coverRigid_iff
#print axioms covering_classification
end RainbowWindow
