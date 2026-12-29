import GapCriterion

namespace RainbowWindow
variable {α : Type}

/-- A rainbow pair identifies the alphabet exactly as two distinct colors. -/
theorem pair_colors {w : Nat → α} (h : Rainbow w 0 2) :
    w 0 ≠ w 1 ∧ ∀ a : α, a=w 0 ∨ a=w 1 := by
  constructor
  · intro he
    have e := h.2 0 1 (by omega) (by omega) (by omega) (by omega) he
    omega
  · intro a
    obtain ⟨i,_,hi,he⟩ := h.1 a
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl | rfl
    · exact Or.inl he.symm
    · exact Or.inr he.symm

/-- On an alphabet consisting of two distinct colors, a rainbow pair
is precisely a change of color. -/
theorem rainbow_pair_iff {w : Nat → α} {a b : α} (hab : a≠b)
    (all : ∀ c : α, c=a ∨ c=b) (j : Nat) :
    Rainbow w j (j+2) ↔ w j ≠ w (j+1) := by
  constructor
  · intro h he
    have e := h.2 j (j+1) (by omega) (by omega) (by omega) (by omega) he
    omega
  · intro h
    constructor
    · intro c
      rcases all (w j) with ha | hb
      · have hb' : w (j+1)=b := by
          rcases all (w (j+1)) with e | e
          · exact False.elim (h (ha.trans e.symm))
          · exact e
        rcases all c with rfl | rfl
        · exact ⟨j,by omega,by omega,ha⟩
        · exact ⟨j+1,by omega,by omega,hb'⟩
      · have ha' : w (j+1)=a := by
          rcases all (w (j+1)) with e | e
          · exact e
          · exact False.elim (h (hb.trans e.symm))
        rcases all c with rfl | rfl
        · exact ⟨j+1,by omega,by omega,ha'⟩
        · exact ⟨j,by omega,by omega,hb⟩
    · intro i l hil hih hll hlh he
      have ei : i=j ∨ i=j+1 := by omega
      have el : l=j ∨ l=j+1 := by omega
      rcases ei with rfl | rfl <;> rcases el with rfl | rfl
      · rfl
      · exact False.elim (h he)
      · exact False.elim (h he.symm)
      · rfl

/-- Matching one initial color and all change flags determines the whole
finite word on a binary alphabet. -/
theorem binary_changes_unique {u v : Nat → α} {a b : α}
    (all : ∀ c : α, c=a ∨ c=b) {s : Nat} (h0 : u 0=v 0)
    (h : ∀ j, j≤s → (u j≠u (j+1) ↔ v j≠v (j+1))) :
    ∀ i, i<s+2 → u i=v i := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hi
    have hj : u j=v j := ih (by omega)
    have H := h j (by omega)
    by_cases hu : u j=u (j+1)
    · have hv : v j=v (j+1) := by
        by_cases hn : v j≠v (j+1)
        · exact False.elim ((H.mpr hn) hu)
        · exact Classical.byContradiction hn
      exact hu.symm.trans (hj.trans hv)
    · have hv := H.mp hu
      rcases all (u j) with ha | hb
      · have A : u (j+1)=b := by
          rcases all (u (j+1)) with e | e
          · exact False.elim (hu (ha.trans e.symm))
          · exact e
        have B : v (j+1)=b := by
          rcases all (v (j+1)) with e | e
          · exact False.elim (hv (hj.symm.trans (ha.trans e.symm)))
          · exact e
        exact A.trans B.symm
      · have A : u (j+1)=a := by
          rcases all (u (j+1)) with e | e
          · exact e
          · exact False.elim (hu (hb.trans e.symm))
        have B : v (j+1)=a := by
          rcases all (v (j+1)) with e | e
          · exact e
          · exact False.elim (hv (hj.symm.trans (hb.trans e.symm)))
        exact A.trans B.symm

/-- Binary profile rigidity holds with arbitrary gap lengths, and even
without the terminal rainbow condition. -/
theorem binary_profile_rigid {w : Nat → α} {s : Nat} (h0 : Rainbow w 0 2) :
    ProfileRigid w 2 s := by
  intro v hp
  have hv : Rainbow v 0 2 := (hp 0 (by omega)).mp h0
  obtain ⟨f,fi,fs,hm⟩ := window_bijection h0 hv
  obtain ⟨hab,all⟩ := pair_colors h0
  let u : Nat → α := fun j => f (w j)
  have hflags (j : Nat) (hj : j≤s) : u j≠u (j+1) ↔ v j≠v (j+1) := by
    exact (rainbow_pair_iff (w:=u) hab all j).symm.trans
      ((rainbow_relabel f fi fs w j (j+2)).trans
        ((hp j hj).trans (rainbow_pair_iff (w:=v) hab all j)))
  exact ⟨f,fi,fs,binary_changes_unique all (hm 0 (by omega) (by omega)) hflags⟩

#print axioms pair_colors
#print axioms rainbow_pair_iff
#print axioms binary_changes_unique
#print axioms binary_profile_rigid
end RainbowWindow
