import ToggleAction

namespace RainbowWindow
variable {α : Type} {a w v : Word α} {k j d n : Nat}
  {P Q : Word α → Prop} {S : Nat → Prop} {U : List Nat}

/-- The finite orbit count of an arbitrary condition on the word. -/
noncomputable def orbitCount (n : Nat) (P : Word α → Prop) := sizeOfSet (Orbits n P)

theorem counts_orbits (ha : Rainbow a 0 k) (n : Nat) (P : Word α → Prop) :
    Counts (Orbits n P) (orbitCount n P) :=
  (counts_partitions ha n).restrict (fun _ ⟨w,_,h⟩ => ⟨w,trivial,h⟩)

theorem orbitCount_pos (ha : Rainbow a 0 k) :
    0 < orbitCount n P ↔ ∃ w, P w := by
  rw [(counts_orbits ha n P).pos_iff]
  exact ⟨fun ⟨_,w,hw,_⟩ => ⟨w,hw⟩,fun ⟨w,hw⟩ => ⟨_,w,hw,rfl⟩⟩

/-- Push a reversible operation down to equality diagrams. There is no
assumption of freeness, even when P is the empty profile. -/
theorem orbitCount_toggle (ha : Rainbow a 0 k) (hk : 2 ≤ k) (hj : j ≤ d)
    (into : ∀ w, P w → Q (toggle k j w)) (back : ∀ w, Q w → P (toggle k j w)) :
    orbitCount (d+k) P = orbitCount (d+k) Q := by
  classical
  let rep := fun D => if h : Orbits (d+k) P D then Classical.choose h else a
  have spec (D : Diagram) (h : Orbits (d+k) P D) :
      P (rep D) ∧ diagram (d+k) (rep D) = D := by
    simpa only [rep,dif_pos h] using Classical.choose_spec h
  let act := fun D => diagram (d+k) (toggle k j (rep D))
  have evalAct (w : Word α) (hw : P w) :
      act (diagram (d+k) w) = diagram (d+k) (toggle k j w) := by
    have eq := (spec _ ⟨w,hw,rfl⟩).2
    exact renamed_iff_diagram.mp (toggle_renamed ha hk hj (renamed_iff_diagram.mpr eq))
  apply Counts.unique _ (counts_orbits ha _ _)
  apply (counts_orbits ha (d+k) P).transport act
  · intro D h
    exact ⟨_,into _ (spec D h).1,rfl⟩
  · intro A B hA hB he
    have t : Renamed (d+k) (toggle k j (rep A)) (toggle k j (rep B)) :=
      renamed_iff_diagram.mpr he
    have u := renamed_iff_diagram.mp (toggle_renamed ha hk hj t)
    simpa only [toggle_twice ha hk,(spec A hA).2,(spec B hB).2] using u
  · rintro _ ⟨w,hw,rfl⟩
    have h := back w hw
    exact ⟨_,⟨_,h,rfl⟩,by rw [evalAct _ h,toggle_twice ha hk]⟩

/-- Failed sites in U are required to be inactive. -/
def Restricted (k d : Nat) (S : Nat → Prop) (U : List Nat) (w : Word α) : Prop :=
  Flags k d S w ∧ ∀ j ∈ U, ¬ Active k j w

def InsertHit (S : Nat → Prop) (j : Nat) := fun i => i=j ∨ S i

def ValidList (d : Nat) (S : Nat → Prop) (U : List Nat) : Prop :=
  U.Nodup ∧ ∀ j ∈ U, j ≤ d ∧ ¬ S j

noncomputable def restrictedCount (α : Type) (k d : Nat) (S : Nat → Prop) (U : List Nat) :=
  orbitCount (d+k) (Restricted (α := α) k d S U)

noncomputable def fibre (α : Type) (k d : Nat) (S : Nat → Prop) :=
  orbitCount (d+k) (Flags (α := α) k d S)

theorem toggled_flags (ha : Rainbow a 0 k) (hk : 2 ≤ k) (hj : j ≤ d)
    (miss : ¬ S j) (h : Active k j w) (flags : Flags k d S w) :
    Flags k d (InsertHit S j) (toggle k j w) := by
  intro i hi
  by_cases he : i=j
  · subst i
    have hh := (toggle_hit_self ha hk h).mpr (fun hit => miss ((flags j hj).mp hit))
    exact iff_of_true hh (Or.inl rfl)
  · simpa only [InsertHit,he,false_or,toggle_hit_other ha hk he] using flags i hi

theorem untoggled_flags (ha : Rainbow a 0 k) (hk : 2 ≤ k) (hj : j ≤ d)
    (miss : ¬ S j) (flags : Flags k d (InsertHit S j) w) :
    Flags k d S (toggle k j w) ∧ Active k j (toggle k j w) := by
  have hit := (flags _ hj).mpr (Or.inl rfl)
  have h := hit_active hk hit
  refine ⟨?_,(toggle_active_self ha hk j w).mpr h⟩
  intro i hi
  by_cases he : i=j
  · subst i
    exact iff_of_false (fun u => (toggle_hit_self ha hk h).mp u hit) miss
  · rw [toggle_hit_other ha hk he]
    simpa only [InsertHit,he,false_or] using flags i hi

theorem split_active (ha : Rainbow a 0 k) (hk : 2 ≤ k) (hj : j ≤ d)
    (miss : ¬ S j) (U : List Nat) :
    restrictedCount α k d S U =
      restrictedCount α k d S (j::U) + restrictedCount α k d (InsertHit S j) U := by
  let live := fun w : Word α => Restricted k d S U w ∧ Active k j w
  have bij : orbitCount (d+k) live = restrictedCount α k d (InsertHit S j) U := by
    apply orbitCount_toggle ha hk hj
    · rintro w ⟨⟨fl,bad⟩,hw⟩
      exact ⟨toggled_flags ha hk hj miss hw fl,
        fun i hi h => bad i hi ((toggle_active ha hk i j w).mp h)⟩
    · rintro w ⟨fl,bad⟩
      obtain ⟨ht,hw⟩ := untoggled_flags ha hk hj miss fl
      exact ⟨⟨ht,fun i hi h => bad i hi ((toggle_active ha hk i j w).mp h)⟩,hw⟩
  rw [← bij]
  have split := (counts_orbits ha (d+k) (Restricted (α:=α) k d S (j::U))).union
    (counts_orbits ha (d+k) live) (by
      rintro D ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
      have e := renamed_iff_diagram.mpr (eu.trans ev.symm)
      exact hu.2 j (by simp) ((active_renamed hk hj e).mpr hv.2))
  apply (counts_orbits ha (d+k) (Restricted (α:=α) k d S U)).unique
  apply split.congr
  intro D
  constructor
  · rintro (⟨w,hw,eq⟩ | ⟨w,hw,eq⟩)
    · exact ⟨w,⟨hw.1,fun i hi => hw.2 i (by simp [hi])⟩,eq⟩
    · exact ⟨w,hw.1,eq⟩
  · rintro ⟨w,hw,eq⟩
    by_cases act : Active k j w
    · exact Or.inr ⟨w,⟨hw,act⟩,eq⟩
    · exact Or.inl ⟨w,⟨hw.1,List.forall_mem_cons.mpr ⟨act,hw.2⟩⟩,eq⟩

/-- Mixed Boolean-lattice difference, taken over the integers.
Expanding the recursion gives one signed summand per subset of U. -/
def difference (f : (Nat → Prop) → Nat) (S : Nat → Prop) : List Nat → Int
  | [] => (f S : Int)
  | j::U => difference f S U - difference f (InsertHit S j) U

theorem mixed_difference (ha : Rainbow a 0 k) (hk : 2 ≤ k) (h : ValidList d S U) :
    difference (fibre α k d) S U = (restrictedCount α k d S U : Int) := by
  induction U generalizing S with
  | nil =>
    have eq : Restricted (α:=α) k d S [] = Flags k d S := by
      funext w
      simp [Restricted]
    simp [difference,fibre,restrictedCount,eq]
  | cons j U ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp h.1
    obtain ⟨hj,miss⟩ := h.2 j (by simp)
    have v : ValidList d S U := ⟨nd,fun i hi => h.2 i (by simp [hi])⟩
    have v' : ValidList d (InsertHit S j) U := by
      refine ⟨nd,?_⟩
      intro i hi
      exact ⟨(v.2 i hi).1,fun he => he.elim
        (fun eq => notin (eq ▸ hi)) (v.2 i hi).2⟩
    rw [difference,ih v,ih v',split_active ha hk hj miss U]
    omega

#print axioms counts_orbits
#print axioms orbitCount_pos
#print axioms orbitCount_toggle
#print axioms toggled_flags
#print axioms untoggled_flags
#print axioms split_active
#print axioms mixed_difference
end RainbowWindow
