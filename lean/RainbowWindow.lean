import Init

namespace RainbowWindow
variable {α : Type}

/-- Occurrence of a color in a half-open interval of positions. -/
def Occurs (w : Nat → α) (lo hi : Nat) (c : α) : Prop :=
  ∃ i : Nat, lo ≤ i ∧ i < hi ∧ w i = c

def Unique (w : Nat → α) (lo hi : Nat) : Prop :=
  ∀ i j : Nat, lo ≤ i → i < hi → lo ≤ j → j < hi → w i = w j → i = j

def Rainbow (w : Nat → α) (lo hi : Nat) : Prop :=
  (∀ c : α, Occurs w lo hi c) ∧ Unique w lo hi

/-- The removed and incoming blocks contain exactly the same colors. -/
def SameColors (w : Nat → α) (a b c d : Nat) : Prop :=
  ∀ x : α, Occurs w a b x ↔ Occurs w c d x

/-- A short shift is rainbow iff its removed and added prefixes
have equal color sets. It is enough that the first window is rainbow
and the final window has no repeated colors. -/
theorem rainbow_shift_iff {w : Nat → α} {k s d : Nat}
    (hs : s ≤ d) (hd : d ≤ k)
    (hfirst : Rainbow w 0 k) (hlast : Unique w d (d+k)) :
    Rainbow w s (s+k) ↔ SameColors w 0 s k (k+s) := by
  constructor
  · intro hmid x
    constructor
    · rintro ⟨i, _, hi, hix⟩
      obtain ⟨j, hjs, hj, hjx⟩ := hmid.1 x
      have hjk : k ≤ j := by
        by_cases H : k ≤ j
        · exact H
        exfalso
        have hEq := hfirst.2 i j (by omega) (by omega) (by omega) (by omega)
          (hix.trans hjx.symm)
        omega
      exact ⟨j, hjk, by omega, hjx⟩
    · rintro ⟨j, hjk, hj, hjx⟩
      obtain ⟨i, _, hi, hix⟩ := hfirst.1 x
      have his : i < s := by
        by_cases H : i < s
        · exact H
        exfalso
        have hEq := hmid.2 i j (by omega) (by omega) (by omega) (by omega)
          (hix.trans hjx.symm)
        omega
      exact ⟨i, by omega, his, hix⟩
  · intro hp
    constructor
    · intro x
      obtain ⟨i, _, hik, hix⟩ := hfirst.1 x
      by_cases his : s ≤ i
      · exact ⟨i, his, by omega, hix⟩
      · obtain ⟨j, hjk, hj, hjx⟩ := (hp x).mp ⟨i, by omega, by omega, hix⟩
        exact ⟨j, by omega, by omega, hjx⟩
    · intro i j his hi hjs hj hij
      by_cases hik : i < k
      · by_cases hjk : j < k
        · exact hfirst.2 i j (by omega) hik (by omega) hjk hij
        · obtain ⟨q, _, hqs, hqj⟩ := (hp (w j)).mpr
            ⟨j, by omega, by omega, rfl⟩
          have hEq := hfirst.2 i q (by omega) hik (by omega) (by omega)
            (hij.trans hqj.symm)
          omega
      · by_cases hjk : j < k
        · obtain ⟨q, _, hqs, hqi⟩ := (hp (w i)).mpr
            ⟨i, by omega, by omega, rfl⟩
          have hEq := hfirst.2 j q (by omega) hjk (by omega) (by omega)
            (hij.symm.trans hqi.symm)
          omega
        · exact hlast i j (by omega) (by omega) (by omega) (by omega) hij

/-- A lone bad window between two rainbow windows, separated by two positions,
forces the two outgoing colors to be added in the opposite order. -/
theorem isolated_defect_swap {w : Nat → α} {k : Nat}
    (hk : 2 ≤ k)
    (hfirst : Rainbow w 0 k)
    (hbad : ¬ Rainbow w 1 (1+k))
    (hlast : Rainbow w 2 (2+k)) :
    w k = w 1 ∧ w (k+1) = w 0 := by
  have hp := (rainbow_shift_iff (w:=w) (k:=k) (s:=2) (d:=2)
    (by omega) hk hfirst hlast.2).mp hlast
  obtain ⟨i, _, hi, hiv⟩ := (hp (w k)).mpr ⟨k, by omega, by omega, rfl⟩
  have hnot : w k ≠ w 0 := by
    intro he
    apply hbad
    apply (rainbow_shift_iff (w:=w) (k:=k) (s:=1) (d:=2)
      (by omega) hk hfirst hlast.2).mpr
    intro x
    constructor
    · rintro ⟨a, _, ha, hax⟩
      have hzero : a = 0 := by omega
      subst a
      exact ⟨k, by omega, by omega, he.trans hax⟩
    · rintro ⟨a, hka, ha, hax⟩
      have hh : a=k := by omega
      subst a
      exact ⟨0, by omega, by omega, he.symm.trans hax⟩
  have hii : i = 1 := by
    by_cases H : i = 1
    · exact H
    exfalso
    have hh : i=0 := by omega
    subst i
    exact hnot hiv.symm
  subst i
  have firstSwap : w k = w 1 := hiv.symm
  obtain ⟨j, hjk, hj, hjv⟩ := (hp (w 0)).mp ⟨0, by omega, by omega, rfl⟩
  have hne : j ≠ k := by
    intro e
    subst j
    exact hnot hjv
  have hjj : j=k+1 := by omega
  subst j
  exact ⟨firstSwap, hjv⟩

#print axioms rainbow_shift_iff
#print axioms isolated_defect_swap
end RainbowWindow
