import WiderWindows

namespace RainbowWindow
variable {α : Type} {a w v : Word α} {m d j i : Nat} {S X : Nat → Prop}

def Change (w : Word α) (i : Nat) := w i ≠ w (i+1)
def Inside (m j i : Nat) := j ≤ i ∧ i+1 < j+m
def Seen (m : Nat) (X : Nat → Prop) (j : Nat) := ∃ i, Inside m j i ∧ X i
def CoverFlags (m d : Nat) (S : Nat → Prop) (w : Word α) :=
  ∀ j, j ≤ d → (Covers m j w ↔ S j)

/-- An edge is permitted if every window observing it has a positive test. -/
def AllowedEdge (m d : Nat) (S : Nat → Prop) (i : Nat) :=
  i+1 < d+m ∧ ∀ j, j ≤ d → Inside m j i → S j

/-- An edge is forced when it is the only permitted edge in some window. -/
def Essential (m d : Nat) (S : Nat → Prop) (i : Nat) :=
  ∃ j, j ≤ d ∧ Inside m j i ∧ ∀ p, Inside m j p → AllowedEdge m d S p → p=i

theorem binary_covers_iff (ha : Rainbow a 0 2) (w : Word α) (m j : Nat) :
    Covers m j w ↔ Seen m (Change w) j := by
  obtain ⟨ne,all⟩ := pair_colors ha
  constructor
  · intro cover
    apply Classical.byContradiction
    intro no
    have same (p : Nat) (pl : j ≤ p) (ph : p < j+m) : w p = w j := by
      induction p with
      | zero => rw [show j=0 by omega]
      | succ p ih =>
        by_cases e : p+1=j
        · rw [e]
        have h : w p = w (p+1) :=
          Classical.byContradiction (fun g => no ⟨p,⟨by omega,ph⟩,g⟩)
        exact h.symm.trans (ih (by omega) (by omega))
    obtain ⟨p,pl,ph,hp⟩ := cover (a 0)
    obtain ⟨q,ql,qh,hq⟩ := cover (a 1)
    exact ne (hp.symm.trans ((same p pl ph).trans ((same q ql qh).symm.trans hq)))
  · rintro ⟨i,⟨il,ih⟩,hi⟩ x
    obtain ⟨p,pl,ph,he⟩ := ((rainbow_pair_iff (w:=w) ne all i).mpr hi).1 x
    exact ⟨p,by omega,by omega,he⟩

theorem binary_path (ha : Rainbow a 0 2) (d : Nat) (X : Nat → Prop) :
    ∃ v : Word α, ∀ i, i+1 < d+m → (Change v i ↔ X i) := by
  obtain ⟨v,h⟩ := realize_flags ha (Nat.le_refl _) (d+m-2) X
  obtain ⟨ne,all⟩ := pair_colors ha
  exact ⟨v,fun i hi => (rainbow_pair_iff ne all i).symm.trans (h i (by omega))⟩

theorem binary_from_edges (ha : Rainbow a 0 2)
    (h : ∀ j, j ≤ d → (Seen m X j ↔ S j)) :
    ∃ v : Word α, CoverFlags m d S v ∧ ∀ i, i+1 < d+m → (Change v i ↔ X i) := by
  obtain ⟨v,hv⟩ := binary_path (m:=m) ha d X
  refine ⟨v,?_,hv⟩
  intro j hj
  apply (binary_covers_iff ha v m j).trans
  apply Iff.trans _ (h _ hj)
  constructor
  · rintro ⟨i,⟨il,ih⟩,hi⟩
    exact ⟨i,⟨il,ih⟩,(hv i (by omega)).mp hi⟩
  · rintro ⟨i,⟨il,ih⟩,hi⟩
    exact ⟨i,⟨il,ih⟩,(hv i (by omega)).mpr hi⟩

theorem change_allowed (ha : Rainbow a 0 2) (h : CoverFlags m d S w)
    (hi : i+1 < d+m) (hc : Change w i) : AllowedEdge m d S i :=
  ⟨hi,fun j hj inh => (h _ hj).mp ((binary_covers_iff ha w m j).mpr ⟨i,inh,hc⟩)⟩

theorem allowed_test (ha : Rainbow a 0 2) (h : CoverFlags m d S w) (j : Nat) (hj : j≤d) :
    Seen m (AllowedEdge m d S) j ↔ S j := by
  constructor
  · rintro ⟨i,inside,hi⟩
    exact hi.2 j hj inside
  · intro hit
    obtain ⟨i,⟨il,ih⟩,hi⟩ := (binary_covers_iff ha w m j).mp ((h j hj).mpr hit)
    exact ⟨i,⟨il,ih⟩,change_allowed ha h (by omega) hi⟩

theorem binary_cover_realizable (ha : Rainbow a 0 2) :
    (∃ w : Word α, CoverFlags m d S w) ↔
      ∀ j, j ≤ d → (Seen m (AllowedEdge m d S) j ↔ S j) := by
  constructor
  · rintro ⟨w,h⟩; exact allowed_test ha h
  · intro h
    obtain ⟨w,hw,_⟩ := binary_from_edges ha h
    exact ⟨w,hw⟩

theorem essential_change (ha : Rainbow a 0 2) (h : CoverFlags m d S w)
    (ok : AllowedEdge m d S i) (ess : Essential m d S i) : Change w i := by
  obtain ⟨j,hj,inside,only⟩ := ess
  have hit := (h j hj).mpr (ok.2 _ hj inside)
  obtain ⟨p,⟨pl,ph⟩,ch⟩ := (binary_covers_iff ha w m j).mp hit
  have eq := only _ ⟨pl,ph⟩ (change_allowed ha h (by omega) ch)
  exact eq ▸ ch

/-- Rigidity of a realized binary profile at arbitrary window length is
uniqueness of its edge cover, characterized by a private test for every edge. -/
theorem binary_cover_rigid (ha : Rainbow a 0 2) (hm : 2 ≤ m) (h : CoverFlags m d S w) :
    CoverRigid w m d ↔ ∀ i, AllowedEdge m d S i → Essential m d S i := by
  constructor
  · intro rig i ok
    have realize (X : Nat → Prop) (hx : ∀ j, j ≤ d → (Seen m X j ↔ S j)) :
        Change w i ↔ X i := by
      obtain ⟨v,hv,eq⟩ := binary_from_edges ha hx
      have ren := rig v (fun j hj => (h j hj).trans (hv j hj).symm)
      have hi := ok.1
      have t := renamed_eq ren (by omega : i<d+m) hi
      exact (not_congr t).trans (eq i hi)
    have ci := (realize _ (allowed_test ha h)).mpr ok
    apply Classical.byContradiction
    intro no
    let less := fun p => AllowedEdge m d S p ∧ p ≠ i
    have lx : ∀ j, j ≤ d → (Seen m less j ↔ S j) := by
      intro j hj
      constructor
      · rintro ⟨p,inside,hp,_⟩
        exact hp.2 j hj inside
      · intro hit
        obtain ⟨p,inside,hp⟩ := (allowed_test ha h _ hj).mpr hit
        by_cases ne : p≠i
        · exact ⟨p,inside,hp,ne⟩
        have e : p=i := Classical.byContradiction ne
        subst p
        apply Classical.byContradiction
        intro empty
        apply no
        exact ⟨j,hj,inside,fun q hq good =>
          Classical.byContradiction (fun neq => empty ⟨q,hq,good,neq⟩)⟩
    exact ((realize less lx).mp ci).2 rfl
  · intro forced v hp
    have hv : CoverFlags m d S v := fun j hj => (hp j hj).symm.trans (h j hj)
    have same (i : Nat) (hi : i≤d+m-2) : Hit 2 i w ↔ Hit 2 i v := by
      have il : i+1 < d+m := by omega
      obtain ⟨ne,all⟩ := pair_colors ha
      apply (rainbow_pair_iff ne all i).trans
      apply Iff.trans _ (rainbow_pair_iff ne all i).symm
      exact ⟨fun g => let ok := change_allowed ha h il g
                      essential_change ha hv ok (forced i ok),
             fun g => let ok := change_allowed ha hv il g
                      essential_change ha h ok (forced i ok)⟩
    obtain ⟨ne,all⟩ := pair_colors ha
    have t : Renamed (d+m-2+2) w v := binary_profile_rigid_unconditional ne all w _ v same
    rwa [show d+m-2+2=d+m by omega] at t

#print axioms binary_covers_iff
#print axioms binary_path
#print axioms binary_from_edges
#print axioms change_allowed
#print axioms allowed_test
#print axioms binary_cover_realizable
#print axioms essential_change
#print axioms binary_cover_rigid
end RainbowWindow
