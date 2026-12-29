import RecordCompletion

/-!
An arc (i,j) is the gap [i,j) between successive copies of one letter.
The source i>0 represents position i-1 and destination j<n represents
position j. The values i=0 and j=n are the two boundary symbols.
Even an empty gap is allowed. In this file the record uses threshold
zero to retain every failure, including short and empty intervals.
-/
namespace RainbowWindow
variable {α : Type} {n i j s t : Nat} {w v : Word α} {Z E : Diagram}

def Arc (n : Nat) (w : Word α) (i j : Nat) : Prop :=
  i≤j ∧ j≤n ∧ ∃ x, ¬ Occurs w i j x ∧
    (0<i → w (i-1)=x) ∧ (j<n → w j=x)

def ArcCover (Z E : Diagram) : Prop :=
  (∀ i j, Z i j → E i j) ∧ ∀ i j, E i j → InBad Z i j

theorem Arc.missing (e : Arc n w i j) : ¬ OntoInterval w i j := by
  obtain ⟨_,_,x,no,_⟩ := e
  exact fun yes => no (yes x)

theorem maximal_arc (bad : MaximalBad 0 n w i j) : Arc n w i j := by
  obtain ⟨len,fin,fail,mx⟩ := bad
  obtain ⟨x,no⟩ := Classical.not_forall.mp fail
  refine ⟨by omega,fin,x,no,?_,?_⟩
  · intro pos
    have yes : OntoInterval w (i-1) j := by
      apply Classical.byContradiction
      intro miss
      have := (mx (i-1) j (by omega) (by omega) fin miss).1
      omega
    obtain ⟨p,lo,hi,eq⟩ := yes x
    have : ¬ i≤p := fun h => no ⟨p,h,hi,eq⟩
    rwa [show i-1=p by omega]
  · intro lt
    have yes : OntoInterval w i (j+1) := by
      apply Classical.byContradiction
      intro miss
      have := (mx i (j+1) (by omega) (by omega) (by omega) miss).2
      omega
    obtain ⟨p,lo,hi,eq⟩ := yes x
    have : ¬ p<j := fun h => no ⟨p,lo,h,eq⟩
    rwa [show j=p by omega]

theorem arc_around_failure (h : i≤j) (last : j≤n) (fail : ¬ OntoInterval w i j) :
    ∃ s t, Arc n w s t ∧ s≤i ∧ j≤t := by
  have sub : InBad (MaximalBad 0 n w) i j :=
    Classical.byContradiction (fun he => fail ((maximal_record 0 n w i j (by omega) last).mpr he))
  obtain ⟨s,t,ms,a,b⟩ := sub
  exact ⟨s,t,maximal_arc ms,a,b⟩

/-- Each maximal failed interval gives a forced arc. The remaining arcs
can be chosen precisely subject to fitting beneath this family. -/
theorem full_record_arcs (h : Antichain 0 n Z) :
    FullRecord 0 n Z w ↔ ArcCover Z (Arc n w) := by
  constructor
  · intro recd
    have within (i j : Nat) (e : Arc n w i j) : InBad Z i j :=
      Classical.byContradiction (fun no => e.missing
        ((recd i j (by simpa using e.1) e.2.1).mpr no))
    refine ⟨?_,within⟩
    intro i j z
    obtain ⟨len,fin⟩ := h.bounds z
    have no : ¬ OntoInterval w i j :=
      fun yes => (recd i j len fin).mp yes ⟨i,j,z,by omega,by omega⟩
    obtain ⟨s,t,e,l,r⟩ := arc_around_failure (by omega : i≤j) fin no
    obtain ⟨p,q,z',a,b⟩ := within _ _ e
    obtain ⟨_,_⟩ := h.maximal z z' (by omega) (by omega)
    rwa [show i=s by omega,show j=t by omega]
  · rintro ⟨forced,within⟩ i j len fin
    constructor
    · rintro yes ⟨s,t,z,l,r⟩
      apply (forced _ _ z).missing
      intro x
      obtain ⟨p,a,b,c⟩ := yes x
      exact ⟨p,by omega,by omega,c⟩
    intro clear
    change OntoInterval w i j
    apply Classical.byContradiction
    intro fail
    obtain ⟨s,t,e,l,r⟩ := arc_around_failure (by omega : i≤j) fin fail
    obtain ⟨p,q,z,a,b⟩ := within _ _ e
    exact clear ⟨p,q,z,by omega,by omega⟩

theorem Arc.incoming (e : Arc n w i j) (f : Arc n w s j) (hj : j<n) : i=s := by
  obtain ⟨a,_,x,mx,lx,rx⟩ := e
  obtain ⟨b,_,y,my,ly,ry⟩ := f
  have eq := (rx hj).symm.trans (ry hj)
  by_cases h : i<s
  · exact False.elim (mx ⟨s-1,by omega,by omega,(ly (by omega)).trans eq.symm⟩)
  by_cases g : s<i
  · exact False.elim (my ⟨i-1,by omega,by omega,(lx (by omega)).trans eq⟩)
  omega

theorem Arc.outgoing (e : Arc n w i j) (f : Arc n w i t) (hi : 0<i) : j=t := by
  obtain ⟨a,a',x,mx,lx,rx⟩ := e
  obtain ⟨b,b',y,my,ly,ry⟩ := f
  have eq := (lx hi).symm.trans (ly hi)
  by_cases h : j<t
  · exact False.elim (my ⟨j,a,h,(rx (by omega)).trans eq⟩)
  by_cases g : t<j
  · exact False.elim (mx ⟨t,b,g,(ry (by omega)).trans eq.symm⟩)
  omega

theorem Arc.internal (e : Arc n w (i+1) j) (hj : j<n) : w i=w j := by
  obtain ⟨_,_,x,_,l,r⟩ := e
  exact (l (by omega)).trans (r hj).symm

theorem Arc.map (e : Arc n w i j) (r : Renamed n w v) : Arc n v i j := by
  obtain ⟨a,b,x,no,l,h⟩ := e
  obtain ⟨f,inj,_,same⟩ := r
  refine ⟨a,b,f x,?_,?_,?_⟩
  · rintro ⟨p,lo,hi,eq⟩
    exact no ⟨p,lo,hi,inj _ _ ((same p (by omega)).trans eq)⟩
  · intro pos
    exact (same (i-1) (by omega)).symm.trans (congrArg f (l pos))
  intro lt
  exact (same j lt).symm.trans (congrArg f (h lt))

/-- It suffices to compare arcs having two real endpoints. -/
theorem extend_arc_equality (h : ∀ i j, j<n → Arc n w (i+1) j → Arc n v (i+1) j)
    (hi : i≤j) (hj : j<n) (same : w i=w j) : v i=v j := by
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    by_cases eq : i=j
    · rw [eq]
    let P (d : Nat) := ∃ t, i≤t ∧ t<j ∧ w t=w j ∧ d=j-t
    obtain ⟨d,⟨t,lo,lt,e,ds⟩,mn⟩ := least_witness P (j-i) ⟨i,Nat.le_refl i,by omega,same,rfl⟩
    have arc : Arc n w (t+1) j := by
      refine ⟨by omega,by omega,w j,?_,fun _ => e,fun _ => rfl⟩
      rintro ⟨p,a,b,c⟩
      exact mn (j-p) (by omega) ⟨p,by omega,b,c,rfl⟩
    exact (ih t lt lo (by omega) (same.trans e.symm)).trans ((h t j hj arc).internal hj)

theorem renamed_iff_internal_arcs :
    Renamed n w v ↔ (∀ i j, j<n → (Arc n w (i+1) j ↔ Arc n v (i+1) j)) := by
  constructor
  · intro r i j _
    have rv := renamed_iff_diagram.mpr (renamed_iff_diagram.mp r).symm
    exact ⟨fun e => e.map r,fun e => e.map rv⟩
  intro h
  apply renamed_iff_diagram.mpr
  have eqs (i j : Nat) (le : i≤j) (hj : j<n) : w i=w j ↔ v i=v j :=
    ⟨extend_arc_equality (fun a b hb => (h a b hb).mp) le hj,
     extend_arc_equality (fun a b hb => (h a b hb).mpr) le hj⟩
  funext i j
  apply propext
  by_cases hi : i<n
  · by_cases hj : j<n
    · simp only [diagram,hi,hj,true_and]
      by_cases le : i≤j
      · exact eqs i j le hj
      rw [eq_comm (a:=w i),eq_comm (a:=v i)]
      exact eqs j i (by omega) hi
    simp [diagram,hj]
  simp [diagram,hi]

#print axioms Arc.missing
#print axioms maximal_arc
#print axioms arc_around_failure
#print axioms full_record_arcs
#print axioms Arc.incoming
#print axioms Arc.outgoing
#print axioms Arc.internal
#print axioms Arc.map
#print axioms extend_arc_equality
#print axioms renamed_iff_internal_arcs
end RainbowWindow
