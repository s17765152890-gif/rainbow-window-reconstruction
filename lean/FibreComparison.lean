import DifferenceSupport

namespace RainbowWindow
variable {α : Type} {a : Word α} {k d i : Nat} {S T : Nat → Prop}

theorem fibre_congr (α : Type) (k : Nat) (eq : ∀ j, j ≤ d → (S j ↔ T j)) :
    fibre α k d S = fibre α k d T := by
  have e : Flags (α:=α) k d S = Flags k d T := by
    funext w
    exact propext ⟨fun h j hj => (h _ hj).trans (eq _ hj),
      fun h j hj => (h _ hj).trans (eq _ hj).symm⟩
  unfold fibre
  rw [e]

theorem fibre_step (ha : Rainbow a 0 k) (hk : 3 ≤ k) (hi : i ≤ d) (miss : ¬ S i) :
    fibre α k d (InsertHit S i) ≤ fibre α k d S ∧
      (fibre α k d (InsertHit S i) = fibre α k d S ↔ Flanked d S i) := by
  have valid : ValidList d S [i] := by
    exact ⟨by simp,by simpa using And.intro hi miss⟩
  have nonneg := mixed_nonnegative ha (by omega) valid
  have iffpos := mixed_positive_iff ha hk valid
  simp only [difference] at nonneg iffpos
  simp only [List.forall_mem_singleton] at iffpos
  constructor
  · omega
  · constructor
    · intro eq
      apply Classical.byContradiction
      intro no
      have := iffpos.mpr no
      omega
    · intro h
      apply Classical.byContradiction
      intro ne
      exact iffpos.mp (by omega) h

theorem isolated_insert (hi : i ≤ d) (added : T i) (miss : ¬ S i) :
    Isolated d S T ↔ Flanked d S i ∧ Isolated d (InsertHit S i) T := by
  constructor
  · intro h
    refine ⟨h i hi added miss,?_⟩
    intro j hj hit absent
    obtain ⟨pos,prev,lt,next⟩ := h j hj hit (fun hs => absent (Or.inr hs))
    exact ⟨pos,Or.inr prev,lt,Or.inr next⟩
  · rintro ⟨⟨ip,im,il,ir⟩,h⟩ j hj hit absent
    by_cases e : j=i
    · subst j
      exact ⟨ip,im,il,ir⟩
    obtain ⟨pos,prev,lt,next⟩ := h j hj hit (by simp [InsertHit,e,absent])
    refine ⟨pos,?_,lt,?_⟩
    · rcases prev with g | g
      · exact False.elim (absent (by rwa [show j=i+1 by omega]))
      · exact g
    · rcases next with g | g
      · exact False.elim (absent (by rwa [show j=i-1 by omega]))
      · exact g

/-- Exact fibre sizes are antitone under inclusion, even at the empty
profile. Equality holds exactly for failures flanked by surviving hits. -/
theorem compare_profiles (ha : Rainbow a 0 k) (hk : 3 ≤ k) (sub : Includes d S T) :
    fibre α k d T ≤ fibre α k d S ∧
      (fibre α k d T = fibre α k d S ↔ Isolated d S T) := by
  have aux (n : Nat) (S : Nat → Prop) (le : Includes d S T)
      (upper : ∀ j, j ≤ d → n ≤ j → T j → S j) :
      fibre α k d T ≤ fibre α k d S ∧
        (fibre α k d T = fibre α k d S ↔ Isolated d S T) := by
    induction n generalizing S with
    | zero =>
      have e := fibre_congr α k (S:=T) (T:=S) (d:=d)
        (fun j hj => ⟨upper j hj (Nat.zero_le _),le j hj⟩)
      exact ⟨Nat.le_of_eq e,iff_of_true e
        (fun j hj hit no => False.elim (no (upper j hj (Nat.zero_le _) hit)))⟩
    | succ n ih =>
      by_cases test : n ≤ d ∧ T n ∧ ¬ S n
      · obtain ⟨hn,hit,miss⟩ := test
        have le' : Includes d (InsertHit S n) T := by
          intro j hj h
          exact h.elim (fun e => e.symm ▸ hit) (le j hj)
        have up : ∀ j, j ≤ d → n ≤ j → T j → InsertHit S n j := by
          intro j hj h t
          by_cases e : j=n
          · exact Or.inl e
          · exact Or.inr (upper j hj (by omega) t)
        obtain ⟨m,e⟩ := ih _ le' up
        obtain ⟨m',e'⟩ := fibre_step ha hk hn miss
        rw [isolated_insert hn hit miss,← e,← e']
        omega
      · apply ih S le
        intro j hj h t
        by_cases e : j=n
        · subst j
          exact Classical.byContradiction (fun no => test ⟨hj,t,no⟩)
        · exact upper j hj (by omega) t
  exact aux (d+1) S sub (by intros; omega)

#print axioms fibre_congr
#print axioms fibre_step
#print axioms isolated_insert
#print axioms compare_profiles
end RainbowWindow
