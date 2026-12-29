import ArcBoundary

namespace RainbowWindow
variable {n h r i j : Nat} {Z E : Diagram} {L R p : Word Nat} {d : Word Nat × Word Nat}

/-- Prescribe which boundary copy each free boundary arc uses. -/
def Assigned (h r : Nat) (Z E : Diagram) (L R : Word Nat)
    (d : Word Nat × Word Nat) (i j : Nat) :=
  Residue Z E (L i) (R j) ∧ (i<h → d.1 i=R j) ∧ (r≤j → d.2 (j-r)=L i)

def Lifts (h r : Nat) (Z E : Diagram) (L R p : Word Nat)
    (d : Word Nat × Word Nat) :=
  Padded 0 (r+h) p ∧ ∀ i, i<r+h → p i<r+h ∧ Assigned h r Z E L R d i (p i)

theorem residue_right {x y : Nat} (g : ArcGraph n (h+1) E) (c : ArcCover Z E)
    (e : Residue Z E x y) (lt : y<n) : ∀ a, ¬ Z a y := by
  intro a z
  have eq := g.incoming e.1 (c.1 _ _ z) lt
  exact e.2 (eq.symm ▸ z)

theorem residue_left {x y : Nat} (g : ArcGraph n (h+1) E) (c : ArcCover Z E)
    (e : Residue Z E x y) (pos : 0<x) : ∀ b, ¬ Z x b := by
  intro b z
  have eq := g.outgoing e.1 (c.1 _ _ z) pos
  exact e.2 (eq.symm ▸ z)

theorem Slots.assign_row (s : Slots n h r Z L R) (g : ArcGraph n (h+1) E)
    (c : ArcCover Z E) (dec : Decorations n h Z E d) (hi : i<r+h) :
    ∃ j, j<r+h ∧ Assigned h r Z E L R d i j := by
  by_cases start : i<h
  · have x := (s.zero i hi).mpr start
    have e := dec.1.index start
    have lt : d.1 i<n := by
      have := (g.bounds e.1).2
      have ne : d.1 i≠n := fun eq => g.full (eq ▸ e.1)
      omega
    obtain ⟨j,hj,eq⟩ := s.right_all _ lt (residue_right g c e lt)
    have ne : ¬ r≤j := by
      intro a; have := (s.last j hj).mpr a; omega
    exact ⟨j,hj,by rw [x,eq]; exact e,fun _ => eq.symm,fun f => False.elim (ne f)⟩
  have xp : 0<L i := Nat.pos_of_ne_zero (fun z => start ((s.zero i hi).mp z))
  obtain ⟨y,ey⟩ := g.tail _ xp (s.lb _ hi)
  have e : Residue Z E (L i) y := ⟨ey,s.left_free _ hi xp _⟩
  have last := (g.bounds ey).2
  by_cases yn : y=n
  · subst y
    obtain ⟨t,ht,eq⟩ := dec.2.find e
    have right := (s.last (r+t) (by omega)).mpr (by omega)
    exact ⟨r+t,by omega,by rwa [right],fun f => False.elim (start f),
      fun _ => by rwa [show r+t-r=t by omega]⟩
  have lt : y<n := by omega
  obtain ⟨j,hj,eq⟩ := s.right_all y lt (residue_right g c e lt)
  have ne : ¬ r≤j := by
    intro a; have := (s.last j hj).mpr a; omega
  exact ⟨j,hj,by rwa [eq],fun f => False.elim (start f),fun f => False.elim (ne f)⟩

theorem Slots.assign_unique {t : Nat} (s : Slots n h r Z L R) (g : ArcGraph n (h+1) E)
    (dec : Decorations n h Z E d) (hi : i<r+h) (hj : j<r+h) (ht : t<r+h)
    (a : Assigned h r Z E L R d i j) (b : Assigned h r Z E L R d i t) : j=t := by
  have same : R j=R t := by
    by_cases x : L i=0
    · have z := (s.zero i hi).mp x
      exact (a.2.1 z).symm.trans (b.2.1 z)
    exact g.outgoing a.1.1 b.1.1 (by omega)
  by_cases lt : R j<n
  · exact s.rinj j t hj ht lt same
  have := s.rb _ hj
  have jn := (s.last j hj).mp (by omega)
  have tn := (s.last t ht).mp (by omega)
  have eq := dec.2.2.1 (j-r) (t-r) (by omega) (by omega) (by omega) (by omega)
    ((a.2.2 jn).trans (b.2.2 tn).symm)
  omega

theorem Slots.assign_injective {t : Nat} (s : Slots n h r Z L R) (g : ArcGraph n (h+1) E)
    (dec : Decorations n h Z E d) (hi : i<r+h) (ht : t<r+h) (hj : j<r+h)
    (a : Assigned h r Z E L R d i j) (b : Assigned h r Z E L R d t j) : i=t := by
  have same : L i=L t := by
    by_cases lt : R j<n
    · exact g.incoming a.1.1 b.1.1 lt
    have := s.rb _ hj
    have z := (s.last j hj).mp (by omega)
    exact (a.2.2 z).symm.trans (b.2.2 z)
  by_cases pos : 0<L i
  · exact s.linj i t hi ht pos same
  have il := (s.zero i hi).mp (by omega)
  have tl := (s.zero t ht).mp (by omega)
  exact dec.1.2.1 i t (by omega) il (by omega) tl ((a.2.1 il).trans (b.2.1 tl).symm)

theorem Slots.lift_exists (s : Slots n h r Z L R) (g : ArcGraph n (h+1) E)
    (c : ArcCover Z E) (dec : Decorations n h Z E d) :
    ∃ p, Lifts h r Z E L R p d := by
  let p := fun i => if hi : i<r+h then Classical.choose (s.assign_row g c dec hi) else 0
  refine ⟨p,fun i ge => by simp [p,show ¬i<r+h by omega],?_⟩
  intro i hi
  simpa only [p,dif_pos hi] using Classical.choose_spec (s.assign_row g c dec hi)

theorem Slots.lift_match (s : Slots n h r Z L R) (g : ArcGraph n (h+1) E)
    (c : ArcCover Z E) (dec : Decorations n h Z E d) (l : Lifts h r Z E L R p d) :
    MatrixPermutation (r+h) (arcBoard Z L R) p ∧ Project Z L R (r+h) p=E := by
  have matchp : BoardMatch (r+h) (arcBoard Z L R) p := by
    refine ⟨fun i hi => (l.2 i hi).1,?_,?_⟩
    · intro i j hi hj eq
      exact s.assign_injective g dec hi hj (l.2 i hi).1 (l.2 i hi).2
        (by rw [eq]; exact (l.2 j hj).2)
    intro i hi
    have e := (l.2 i hi).2.1.1
    exact ⟨(g.bounds e).1,c.2 _ _ e⟩
  refine ⟨⟨l.1,matchp⟩,?_⟩
  funext x y
  apply propext
  constructor
  · rintro (z|⟨i,hi,rfl,rfl⟩)
    · exact c.1 _ _ z
    exact (l.2 i hi).2.1.1
  intro e
  by_cases z : Z x y
  · exact .inl z
  have res : Residue Z E x y := ⟨e,z⟩
  by_cases zero : x=0
  · subst x
    obtain ⟨i,lt,eq⟩ := dec.1.find res
    exact .inr ⟨i,by omega,(s.zero _ (by omega)).mpr lt,
      ((l.2 i (by omega)).2.2.1 lt).symm.trans eq⟩
  have pos : 0<x := by omega
  obtain ⟨a,b⟩ := g.bounds e
  obtain ⟨i,hi,rfl⟩ := s.left_all x pos (by omega) (residue_left g c res pos)
  exact .inr ⟨i,hi,rfl,g.outgoing (l.2 i hi).2.1.1 e pos⟩

#print axioms residue_right
#print axioms residue_left
#print axioms Slots.assign_row
#print axioms Slots.assign_unique
#print axioms Slots.assign_injective
#print axioms Slots.lift_exists
#print axioms Slots.lift_match
end RainbowWindow
