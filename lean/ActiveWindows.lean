import CodeOrder

namespace RainbowWindow
variable {α : Type} {a w v : Word α} {k j m : Nat} {x y : α}

def DistinctAt (m j : Nat) (w : Word α) : Prop := Unique w j (j+m)

/-- The two length-(k-1) factors on the sides of a window are distinct
internally. The letters at the two ends may agree with each other. -/
def Active (k j : Nat) (w : Word α) : Prop :=
  DistinctAt (k-1) j w ∧ DistinctAt (k-1) (j+1) w

theorem hit_active (hk : 2 ≤ k) (h : Hit k j w) : Active k j w :=
  ⟨fun i p il ih pl ph he => h.2 i p il (by omega) pl (by omega) he,
   fun i p il ih pl ph he => h.2 i p (by omega) (by omega) (by omega) (by omega) he⟩

theorem counts_distinct (hu : DistinctAt m j w) : Counts (Occurs w j (j+m)) m := by
  have h : Unique (shift j w) 0 m := (offset_unique w j m).mpr hu
  exact ⟨letters (shift j w) m,letters_nodup h (Nat.le_refl _),
    fun x => (letters_mem _ _ _).trans (offset_occurs w j m x),by simp [letters]⟩

theorem distinct_hit (ha : Rainbow a 0 k) (hu : DistinctAt k j w) : Hit k j w := by
  have e := (counts_distinct hu).embedding (frame_counts ha) id
    (fun _ _ => trivial) (fun _ _ _ _ h => h)
  refine ⟨?_,hu⟩
  intro x
  obtain ⟨z,hz,ez⟩ := e.2.mp rfl x trivial
  exact (show z=x from ez) ▸ hz

theorem missing_letter (ha : Rainbow a 0 k) (hk : 2 ≤ k) (hu : DistinctAt (k-1) j w) :
    ∃ y, ¬ Occurs w j (j+(k-1)) y := by
  have e := (counts_distinct hu).embedding (frame_counts ha) id
    (fun _ _ => trivial) (fun _ _ _ _ h => h)
  apply Classical.byContradiction
  intro hn
  have eq := e.2.mpr (fun y _ => ⟨y,Classical.byContradiction (fun g => hn ⟨y,g⟩),rfl⟩)
  omega

theorem active_hit_iff (ha : Rainbow a 0 k) (hk : 2 ≤ k) (h : Active k j w) :
    Hit k j w ↔ w j ≠ w (j+(k-1)) := by
  constructor
  · intro hit he
    have := hit.2 j (j+(k-1)) (by omega) (by omega) (by omega) (by omega) he
    omega
  · intro ne
    apply distinct_hit ha
    intro i p il ih pl ph he
    by_cases e : i = j
    · subst i
      by_cases g : p = j+(k-1)
      · subst p; exact False.elim (ne he)
      exact h.1 _ _ (by omega) (by omega) (by omega) (by omega) he
    by_cases g : p = j
    · subst p
      by_cases z : i = j+(k-1)
      · subst i; exact False.elim (ne he.symm)
      exact h.1 _ _ (by omega) (by omega) (by omega) (by omega) he
    exact h.2 _ _ (by omega) (by omega) (by omega) (by omega) he

/-- Complete an injective prefix of k-1 letters by the missing color. -/
def Completion (w : Word α) (k j : Nat) (y : α) :=
  Hit k j (fun i => if i=j+(k-1) then y else w i)

theorem completion_of_missing (ha : Rainbow a 0 k) (h : DistinctAt (k-1) j w)
    (hy : ¬ Occurs w j (j+(k-1)) y) (hk : 2 ≤ k) : Completion w k j y := by
  apply distinct_hit ha
  intro i p il ih pl ph eq
  by_cases u : i = j+(k-1) <;> by_cases v : p = j+(k-1)
  · omega
  · simp only [if_pos u,if_neg v] at eq
    exact False.elim (hy ⟨p,pl,by omega,eq.symm⟩)
  · simp only [if_neg u,if_pos v] at eq
    exact False.elim (hy ⟨i,il,by omega,eq⟩)
  · simp only [if_neg u,if_neg v] at eq
    exact h i p il (by omega) pl (by omega) eq

theorem Completion.missing (h : Completion w k j y) (hk : 2 ≤ k) :
    ¬ Occurs w j (j+(k-1)) y := by
  rintro ⟨i,il,ih,he⟩
  have e := h.2 i (j+(k-1)) il (by omega) (by omega) (by omega)
    (by simp [show i≠j+(k-1) by omega,he])
  omega

theorem Completion.unique (h : Completion w k j y) (g : Completion w k j x)
    (hk : 2 ≤ k) : y = x := by
  obtain ⟨i,il,ih,he⟩ := g.1 y
  by_cases e : i=j+(k-1)
  · simpa [e] using he.symm
  · exact False.elim (h.missing hk ⟨i,il,by omega,by simpa [e] using he⟩)

theorem hit_completion (h : Hit k j w) : Completion w k j (w (j+(k-1))) := by
  apply (hit_local (k:=k) (Nat.le_refl j) _ w ?_).mpr h
  intro i _
  by_cases e : i=j+(k-1) <;> simp [e]

/-- At an inactive site no exchange will be made. -/
noncomputable def partner (k j : Nat) (w : Word α) : α := by
  classical
  exact if h : Active k j w ∧ ∃ x, Completion w k j x then
    Classical.choose h.2 else w j

theorem active_partner (ha : Rainbow a 0 k) (hk : 2 ≤ k) (h : Active k j w) :
    Completion w k j (partner k j w) := by
  obtain ⟨y,hy⟩ := missing_letter ha hk h.1
  have he : Active k j w ∧ ∃ x, Completion w k j x :=
    ⟨h,y,completion_of_missing ha h.1 hy hk⟩
  unfold partner
  rw [dif_pos he]
  exact Classical.choose_spec he.2

theorem inactive_partner (h : ¬ Active k j w) : partner k j w = w j := by
  simp [partner,h]

theorem partner_ne (ha : Rainbow a 0 k) (hk : 2 ≤ k) (h : Active k j w) :
    w j ≠ partner k j w :=
  fun he => (active_partner ha hk h).missing hk ⟨j,by omega,by omega,he⟩

theorem active_last (ha : Rainbow a 0 k) (hk : 2 ≤ k) (h : Active k j w) :
    w (j+(k-1)) = w j ∨ w (j+(k-1)) = partner k j w := by
  by_cases e : w j = w (j+(k-1))
  · exact Or.inl e.symm
  · exact Or.inr ((hit_completion ((active_hit_iff ha hk h).mpr e)).unique
      (active_partner ha hk h) hk)

#print axioms hit_active
#print axioms counts_distinct
#print axioms distinct_hit
#print axioms missing_letter
#print axioms active_hit_iff
#print axioms completion_of_missing
#print axioms Completion.missing
#print axioms Completion.unique
#print axioms hit_completion
#print axioms active_partner
#print axioms inactive_partner
#print axioms partner_ne
#print axioms active_last
end RainbowWindow
