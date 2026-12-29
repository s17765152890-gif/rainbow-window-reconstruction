import FibreComparison
import AllProfiles

namespace RainbowWindow
variable {α : Type} {a w v : Word α} {k d : Nat} {S : Nat → Prop}

theorem orbitCount_one_iff (ha : Rainbow a 0 k) (h : Flags k d S w) :
    fibre α k d S = 1 ↔ ProfileRigid w k d := by
  have hc := counts_orbits ha (d+k) (Flags (α:=α) k d S)
  constructor
  · intro one
    unfold fibre at one
    rw [one] at hc
    obtain ⟨xs,_,he,hl⟩ := hc
    intro v hp
    have hv : Flags k d S v := fun j hj => (hp j hj).symm.trans (h j hj)
    have hwD := (he _).mpr ⟨w,h,rfl⟩
    have hvD := (he _).mpr ⟨v,hv,rfl⟩
    have eq : diagram (d+k) w = diagram (d+k) v := by
      cases xs with
      | nil => simp at hl
      | cons x xs =>
        have e : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
        subst xs
        exact (List.mem_singleton.mp hwD).trans (List.mem_singleton.mp hvD).symm
    exact renamed_iff_diagram.mpr eq
  · intro rig
    apply hc.unique
    apply counts_single (diagram (d+k) w) ⟨w,h,rfl⟩
    rintro D ⟨v,hv,rfl⟩
    exact (renamed_iff_diagram.mp
      (rig v (fun j hj => (h j hj).trans (hv j hj).symm))).symm

theorem all_hits_one (ha : Rainbow a 0 k) (hk : 2 ≤ k) (d : Nat) :
    fibre α k d (fun _ => True) = 1 := by
  obtain ⟨w,hw⟩ := realize_flags ha hk d (fun _ => True)
  have h (j : Nat) (hj : j≤d) := (hw j hj).mpr trivial
  apply (orbitCount_one_iff ha hw).mpr
  intro v hp
  exact short_gap_unique hk (by simpa [Hit] using h 0 (by omega)) (h d (by omega))
    (fun _ _ _ _ => Or.inl (h _ (by omega))) hp

/-- Specialization of the comparison theorem to the top profile.
Every failed position must have an immediate hit on each side. -/
theorem fibre_one_iff (ha : Rainbow a 0 k) (hk : 3 ≤ k) (d : Nat) (S : Nat → Prop) :
    fibre α k d S = 1 ↔ ∀ j, j ≤ d → ¬ S j → Flanked d S j := by
  have e := (compare_profiles (T:=fun _ => True) (S:=S) (d:=d) ha hk
    (fun _ _ _ => trivial)).2
  rw [all_hits_one ha (by omega)] at e
  exact eq_comm.trans (e.trans ⟨fun h j hj => h j hj trivial,fun h j hj _ => h j hj⟩)

/-- Within the class with every (k-1)-window distinct, every binary
profile has a representative. This is the Pansiot subclass. -/
theorem active_realization (ha : Rainbow a 0 k) (hk : 2≤k) (d : Nat) (S : Nat → Prop) :
    ∃ v : Word α, Flags k d S v ∧ ∀ j, j≤d → Active k j v := by
  obtain ⟨w,hw⟩ := realize_flags ha hk d (fun _ => True)
  have full (j : Nat) (hj : j ≤ d) := hit_active hk ((hw j hj).mpr trivial)
  obtain ⟨v,hv,act⟩ := prescribe_active (d:=d) (S:=S) ha hk (fun j hj _ => full j hj)
  exact ⟨v,hv,fun j hj => (act j).mpr (full j hj)⟩

/-- Simultaneously make each active bit a hit and pull equality back
through the same involutions on both words. -/
theorem active_unique (ha : Rainbow a 0 k) (hk : 2 ≤ k)
    (hw : ∀ j, j ≤ d → Active k j w) (hv : ∀ j, j ≤ d → Active k j v)
    (same : ∀ j, j ≤ d → (Hit k j w ↔ Hit k j v)) :
    Renamed (d+k) w v := by
  have aux (n : Nat) (u z : Word α)
      (au : ∀ j, j ≤ d → Active k j u) (az : ∀ j, j ≤ d → Active k j z)
      (eq : ∀ j, j ≤ d → (Hit k j u ↔ Hit k j z))
      (good : ∀ j, j ≤ d → n ≤ j → Hit k j u) : Renamed (d+k) u z := by
    induction n generalizing u z with
    | zero =>
      have h (j : Nat) (hj : j ≤ d) := good j hj (Nat.zero_le _)
      exact short_gap_unique hk (by simpa [Hit] using h 0 (by omega)) (h d (by omega))
        (fun _ _ _ _ => Or.inl (h _ (by omega))) eq
    | succ n ih =>
      by_cases hn : n ≤ d ∧ ¬ Hit k n u
      · obtain ⟨hn,bad⟩ := hn
        have tu := (toggle_hit_self ha hk (au n hn)).mpr bad
        have tz := (toggle_hit_self ha hk (az n hn)).mpr
          (fun h => bad ((eq n hn).mpr h))
        have h := ih (toggle k n u) (toggle k n z)
          (fun j hj => (toggle_active ha hk j n u).mpr (au j hj))
          (fun j hj => (toggle_active ha hk j n z).mpr (az j hj)) (by
            intro j hj
            by_cases e : j=n
            · subst j; exact iff_of_true tu tz
            · exact (toggle_hit_other ha hk e u).trans
                ((eq j hj).trans (toggle_hit_other ha hk e z).symm)) (by
            intro j hj ge
            by_cases e : j=n
            · subst j; exact tu
            · exact (toggle_hit_other ha hk e u).mpr (good j hj (by omega)))
        simpa only [toggle_twice ha hk] using toggle_renamed ha hk hn h
      · apply ih u z au az eq
        intro j hj ge
        by_cases h : j=n
        · subst j; exact Classical.byContradiction (fun bad => hn ⟨hj,bad⟩)
        · exact good j hj (by omega)
  exact aux (d+1) w v hw hv same (by intros; omega)

#print axioms orbitCount_one_iff
#print axioms all_hits_one
#print axioms fibre_one_iff
#print axioms active_realization
#print axioms active_unique
end RainbowWindow
