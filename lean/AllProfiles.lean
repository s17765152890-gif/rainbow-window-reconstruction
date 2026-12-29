import BinaryProfile

namespace RainbowWindow
variable {α : Type}

/-- There is always a permutation sending a specified letter to another. -/
theorem match_letter (x y : α) :
    ∃ f : α → α, (∀ a b, f a = f b → a = b) ∧ (∀ b, ∃ a, f a = b) ∧ f x = y := by
  classical
  let f (u : α) := if u = x then y else if u = y then x else u
  have fx : f x = y := by simp [f]
  have fy : f y = x := by by_cases h : y = x <;> simp [f, h]
  have twice (u : α) : f (f u) = u := by
    by_cases hx : u = x
    · rw [hx, fx, fy]
    by_cases hy : u = y
    · rw [hy, fy, fx]
    simp [f, hx, hy]
  refine ⟨f, ?_, fun b => ⟨f b, twice b⟩, fx⟩
  intro a b hab
  exact (twice a).symm.trans ((congrArg f hab).trans (twice b))

/-- Neither endpoint needs to be rainbow, even if there are no changes. -/
theorem binary_profile_rigid_unconditional {a b : α}
    (hab : a ≠ b) (hα : ∀ c : α, c = a ∨ c = b) (w : Nat → α) (s : Nat) :
    ProfileRigid w 2 s := by
  intro v hp
  obtain ⟨f, fi, fs, h0⟩ := match_letter (w 0) (v 0)
  refine ⟨f, fi, fs, binary_changes_unique (u := fun i => f (w i)) hα h0 ?_⟩
  intro j hj
  exact (rainbow_pair_iff (w := fun i => f (w i)) hab hα j).symm.trans
    ((rainbow_relabel f fi fs w j (j+2)).trans
      ((hp j hj).trans (rainbow_pair_iff (w := v) hab hα j)))

/-- A position belonging to just one tested window can be changed if
that window failed. Toggle equality with a second position, retaining
a repeat among the three indicated positions in the changed word. -/
theorem exposed_position {w : Nat → α} {k s l e p q : Nat}
    (two : ∃ a b : α, a ≠ b)
    (hl : l ≤ s) (he : l ≤ e) (he' : e < l+k)
    (hp : l ≤ p) (hp' : p < l+k) (hq : l ≤ q) (hq' : q < l+k)
    (ep : e ≠ p) (eq' : e ≠ q) (pq : p ≠ q)
    (only : ∀ j, j ≤ s → j ≤ e → e < j+k → j = l)
    (bad : ¬ Rainbow w l (l+k)) : ¬ ProfileRigid w k s := by
  classical
  obtain ⟨c, toggle, dup⟩ :
      ∃ c, (c = w p ↔ w e ≠ w p) ∧ (c = w p ∨ c = w q ∨ w p = w q) := by
    by_cases h : w e = w p
    · by_cases t : w p = w q
      · obtain ⟨x,y,hxy⟩ := two
        obtain ⟨u,hu⟩ : ∃ u, u ≠ w p := by
          by_cases hx : x = w p
          · exact ⟨y, fun hy => hxy (hx.trans hy.symm)⟩
          · exact ⟨x, hx⟩
        exact ⟨u, by simp [hu,h], Or.inr (Or.inr t)⟩
      · exact ⟨w q, by simp [Ne.symm t,h], Or.inr (Or.inl rfl)⟩
    · exact ⟨w p, by simp [h], Or.inl rfl⟩
  let v (i : Nat) := if i = e then c else w i
  have ve : v e = c := by simp [v]
  have vp : v p = w p := by simp [v, Ne.symm ep]
  have vq : v q = w q := by simp [v, Ne.symm eq']
  have bad' : ¬ Rainbow v l (l+k) := by
    intro hr
    rcases dup with d | d | d
    · exact ep (hr.2 e p he he' hp hp' (ve.trans (d.trans vp.symm)))
    · exact eq' (hr.2 e q he he' hq hq' (ve.trans (d.trans vq.symm)))
    · exact pq (hr.2 p q hp hp' hq hq' (vp.trans (d.trans vq.symm)))
  have prof (j : Nat) (hj : j ≤ s) : Rainbow w j (j+k) ↔ Rainbow v j (j+k) := by
    by_cases h : j = l
    · subst j
      exact iff_of_false bad bad'
    apply rainbow_congr
    intro i hi hi'
    have hn : i ≠ e := fun H => h (only j hj (H ▸ hi) (H ▸ hi'))
    simp [v, hn]
  intro rig
  obtain ⟨f, fi, _, hf⟩ := rig v prof
  have fe := (hf e (by omega)).trans ve
  have fp := (hf p (by omega)).trans vp
  by_cases h : w e = w p
  · exact toggle.mp (fe.symm.trans ((congrArg f h).trans fp)) h
  · exact h (fi _ _ (fe.trans ((toggle.mpr h).trans fp.symm)))

/-- For k at least three rigidity itself forces both endpoint tests.
The two-letter lower bound on the alphabet suffices for this step. -/
theorem rigid_endpoints {w : Nat → α} {k s : Nat} (hk : 3 ≤ k)
    (two : ∃ a b : α, a ≠ b) (h : ProfileRigid w k s) :
    Rainbow w 0 k ∧ Rainbow w s (s+k) := by
  constructor
  · have hh : Rainbow w 0 (0+k) := by
      apply Classical.byContradiction
      intro bad
      exact exposed_position (e := 0) (p := 1) (q := 2) two (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by intros; omega) bad h
    simpa using hh
  · apply Classical.byContradiction
    intro bad
    exact exposed_position (e := s+k-1) (p := s) (q := s+1) two (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by intros; omega) bad h

/-- Complete criterion on all profiles, including the empty profile. -/
theorem profile_rigid_iff {w : Nat → α} {k s : Nat} (hk : 3 ≤ k)
    (two : ∃ a b : α, a ≠ b) :
    ProfileRigid w k s ↔ Rainbow w 0 k ∧ Rainbow w s (s+k) ∧
      (∀ j, 0 < j → j ≤ s → Rainbow w j (j+k) →
        Rainbow w (j-1) (j-1+k) ∨ (2 ≤ j ∧ Rainbow w (j-2) (j-2+k))) := by
  constructor
  · intro h
    obtain ⟨h0,hs⟩ := rigid_endpoints hk two h
    exact ⟨h0,hs,(profile_rigid_iff_short_gaps hk h0 hs).mp h⟩
  · rintro ⟨h0,hs,hpred⟩
    exact (profile_rigid_iff_short_gaps hk h0 hs).mpr hpred

#print axioms match_letter
#print axioms binary_profile_rigid_unconditional
#print axioms exposed_position
#print axioms rigid_endpoints
#print axioms profile_rigid_iff
end RainbowWindow
