import ArcLift

namespace RainbowWindow
variable {α : Type} {n h r : Nat} {Z E : Diagram} {L R p q : Word Nat}
  {d b : Word Nat × Word Nat} {a : Word α}

theorem listing_of_map {P : Nat → Prop} (u : Word Nat)
    (into : ∀ i, i<h → P (u i))
    (inj : ∀ i j, i<h → j<h → u i=u j → i=j)
    (onto : ∀ x, P x → ∃ i, i<h ∧ u i=x) :
    Listing h P (cut 0 h u) := by
  refine ⟨cut_padded _ _ _,?_,?_⟩
  · intro i j _ hi _ hj eq
    exact inj i j hi hj (by simpa [cut,hi,hj] using eq)
  intro x
  constructor
  · rintro ⟨i,_,hi,eq⟩
    rw [show x=u i by simpa [cut,hi] using eq.symm]
    exact into _ hi
  intro e
  obtain ⟨i,hi,eq⟩ := onto x e
  exact ⟨i,by omega,hi,by simpa [cut,hi] using eq⟩

theorem Slots.decorate (s : Slots n h r Z L R)
    (perm : MatrixPermutation (r+h) (arcBoard Z L R) p) :
    ∃ d, Decorations n h Z (Project Z L R (r+h) p) d ∧
      Lifts h r Z (Project Z L R (r+h) p) L R p d := by
  have g := perm.2
  let inv (j : Nat) := if hj : j<r+h then Classical.choose (g.onto j hj) else 0
  have spec (j : Nat) (hj : j<r+h) : inv j<r+h ∧ p (inv j)=j := by
    simpa only [inv,dif_pos hj] using Classical.choose_spec (g.onto j hj)
  let u := fun i => R (p i)
  let v := fun i => L (inv (r+i))
  refine ⟨(cut 0 h u,cut 0 h v),⟨?_,?_⟩,perm.1,?_⟩
  · apply listing_of_map
    · intro i hi
      exact (s.residue_iff g).mpr ⟨i,by omega,(s.zero _ (by omega)).mpr hi,rfl⟩
    · intro i j hi hj eq
      have lt := g.below i (by omega)
      have col := s.real_col lt ((s.zero _ (by omega)).mpr hi) (g.edge i (by omega))
      exact g.inj i j (by omega) (by omega)
        (s.rinj _ _ lt (g.below j (by omega)) col eq)
    intro y e
    obtain ⟨i,hi,z,eq⟩ := (s.residue_iff g).mp e
    exact ⟨i,(s.zero _ hi).mp z,eq⟩
  · apply listing_of_map
    · intro i hi
      obtain ⟨lt,eq⟩ := spec (r+i) (by omega)
      exact (s.residue_iff g).mpr ⟨_,lt,rfl,by rw [eq]; exact (s.last (r+i) (by omega)).mpr (by omega)⟩
    · intro i j hi hj eq
      obtain ⟨a',ei⟩ := spec (r+i) (by omega)
      obtain ⟨b',ej⟩ := spec (r+j) (by omega)
      have nt : R (p (inv (r+i)))=n := by
        rw [ei]; exact (s.last (r+i) (by omega)).mpr (by omega)
      have pos := s.real_row nt (g.edge _ a')
      have := congrArg p (s.linj _ _ a' b' pos eq)
      omega
    intro x e
    obtain ⟨i,hi,eq,last⟩ := (s.residue_iff g).mp e
    have fin := g.below i hi
    have ge := (s.last _ fin).mp last
    have back := spec (p i) fin
    have b' := g.inj _ _ back.1 hi back.2
    exact ⟨p i-r,by omega,by simpa only [v,show r+(p i-r)=p i by omega,b'] using eq⟩
  intro i hi
  have fin := g.below i hi
  refine ⟨fin,(s.residue_iff g).mpr ⟨i,hi,rfl,rfl⟩,?_,?_⟩
  · intro lt; simp [cut,u,lt]
  intro ge
  have back := spec (p i) fin
  have b' := g.inj _ _ back.1 hi back.2
  simp [cut,v,show p i-r<h by omega,show r+(p i-r)=p i by omega,b']

theorem Slots.lift_unique (s : Slots n h r Z L R) (g : ArcGraph n (h+1) E)
    (dec : Decorations n h Z E d)
    (u : Lifts h r Z E L R p d) (v : Lifts h r Z E L R q d) : p=q := by
  funext i
  by_cases lt : i<r+h
  · exact s.assign_unique g dec lt (u.2 i lt).1 (v.2 i lt).1 (u.2 i lt).2 (v.2 i lt).2
  rw [u.1 i (by omega),v.1 i (by omega)]

theorem decoration_unique (g : BoardMatch (r+h) (arcBoard Z L R) p)
    (d1 : Decorations n h Z E d) (d2 : Decorations n h Z E b)
    (u : Lifts h r Z E L R p d) (v : Lifts h r Z E L R p b) : d=b := by
  apply Prod.ext
  · funext i
    by_cases lt : i<h
    · exact ((u.2 i (by omega)).2.2.1 lt).trans ((v.2 i (by omega)).2.2.1 lt).symm
    rw [d1.1.1 i (by omega),d2.1.1 i (by omega)]
  funext j
  by_cases lt : j<h
  · obtain ⟨i,hi,eq⟩ := g.onto (r+j) (by omega)
    have a' := (u.2 i hi).2.2.2 (by omega)
    have b' := (v.2 i hi).2.2.2 (by omega)
    rw [show p i-r=j by omega] at a' b'
    exact a'.trans b'.symm
  rw [d1.2.1 j (by omega),d2.2.1 j (by omega)]

theorem Slots.project_multiplicity (s : Slots n h r Z L R) (ha : Rainbow a 0 (h+1))
    (g : ArcGraph n (h+1) E) (c : ArcCover Z E) :
    Counts (fun p => MatrixPermutation (r+h) (arcBoard Z L R) p ∧
      Project Z L R (r+h) p=E) (fact h * fact h) := by
  classical
  let f := fun d => if hd : Decorations n h Z E d
    then Classical.choose (s.lift_exists g c hd) else id
  have spec (d) (hd : Decorations n h Z E d) : Lifts h r Z E L R (f d) d := by
    simpa only [f,dif_pos hd] using Classical.choose_spec (s.lift_exists g c hd)
  apply (s.decoration_count ha g c).transport f
  · intro d hd
    exact s.lift_match g c hd (spec d hd)
  · intro d b hd hb eq
    have m := (s.lift_match g c hd (spec d hd)).1.2
    exact decoration_unique m hd hb (spec d hd) (by rw [eq]; exact spec b hb)
  rintro p ⟨perm,rfl⟩
  obtain ⟨d,hd,l⟩ := s.decorate perm
  exact ⟨d,hd,s.lift_unique g hd (spec d hd) l⟩

/-- The permanent is defined by counting permutations on the allowed board.
Division is avoided. Each chain partition has h!^2 lifts. -/
theorem arc_permanent (ha : Rainbow a 0 (h+1)) (s : Slots n h r Z L R) :
    Counts (MatrixPermutation (r+h) (arcBoard Z L R))
      (orbitCount n (fun w : Word α => OntoInterval w 0 n ∧ FullRecord 0 n Z w)
        * (fact h * fact h)) := by
  apply (counts_arc_graphs ha s.chain).fibres (Project Z L R (r+h))
  · intro p perm
    exact ⟨s.project_graph perm.2,project_cover perm.2⟩
  intro E e
  exact s.project_multiplicity ha e.1 e.2

#print axioms listing_of_map
#print axioms Slots.decorate
#print axioms Slots.lift_unique
#print axioms decoration_unique
#print axioms Slots.project_multiplicity
#print axioms arc_permanent
end RainbowWindow
