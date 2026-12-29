import ArcSlots

namespace RainbowWindow
variable {α : Type} {h r n k : Nat} {Z E : Diagram} {L R u v : Word Nat} {a w : Word α}

/-- The k distinct terminal arcs are indexed by the last positions of
the k letters, shifted by one. -/
theorem terminal_arcs (ha : Rainbow a 0 k) (hit : OntoInterval w 0 n) :
    Counts (fun i => Arc n w i n) k := by
  have finite := (counts_indices (n+1)).restrict (Q:=fun i => Arc n w i n)
    (by intro i e; have := e.1; omega)
  have pos (i : Nat) (e : Arc n w i n) : 0<i := by
    by_cases eq : i=0
    · subst i; exact False.elim (e.missing hit)
    omega
  have count : Counts (fun _ : α => True) (sizeOfSet (fun i => Arc n w i n)) := by
    apply finite.transport (fun i => w (i-1)) (fun _ _ => trivial)
    · intro i j e f eq
      have pi := pos i e
      have pj := pos j f
      obtain ⟨a',_,x,mx,lx,_⟩ := e
      obtain ⟨b',_,y,my,ly,_⟩ := f
      by_cases lt : i<j
      · exact False.elim (mx ⟨j-1,by omega,by omega,eq.symm.trans (lx pi)⟩)
      by_cases gt : j<i
      · exact False.elim (my ⟨i-1,by omega,by omega,eq.trans (ly pj)⟩)
      omega
    intro x _
    obtain ⟨p,_,lt,eq⟩ := hit x
    let P (d : Nat) := ∃ i, i<n ∧ w i=x ∧ d=n-i
    obtain ⟨d,⟨i,a',e,ds⟩,mn⟩ := least_witness P (n-p) ⟨p,lt,eq,rfl⟩
    refine ⟨i+1,⟨by omega,by omega,x,?_,fun _ => e,by omega⟩,e⟩
    rintro ⟨j,lo,hi,g⟩
    exact mn (n-j) (by omega) ⟨j,hi,g,rfl⟩
  exact count.unique (frame_counts ha) ▸ finite

theorem Counts.remove_one {P Q : Nat → Prop}
    (g : Counts P (h+1)) (f : Counts Q 1) (sub : ∀ i, Q i → P i) :
    Counts (fun i => P i ∧ ¬ Q i) h := by
  have rest := g.restrict (Q:=fun i => P i ∧ ¬ Q i) (fun _ hi => hi.1)
  have eq := (rest.union f (fun _ hi => hi.2)).unique (g.congr (by
    intro i
    constructor
    · intro e
      exact (Classical.em (Q i)).elim Or.inr (fun hn => Or.inl ⟨e,hn⟩)
    intro e
    exact e.elim And.left (sub _)))
  exact Nat.succ.inj eq ▸ rest

theorem Slots.residual_counts (s : Slots n h r Z L R) (ha : Rainbow a 0 (h+1))
    (g : ArcGraph n (h+1) E) (c : ArcCover Z E) :
    Counts (Residue Z E 0) h ∧ Counts (fun i => Residue Z E i n) h := by
  obtain ⟨x,front⟩ := s.front
  obtain ⟨y,back⟩ := s.back
  have ends : Counts (fun i => E i n) (h+1) := by
    obtain ⟨w,hit,rfl⟩ := g.realize ha
    exact terminal_arcs ha hit
  have left : Counts (Z 0) 1 :=
    counts_single x front (fun _ j => s.chain.right j front)
  have right : Counts (fun i => Z i n) 1 :=
    counts_single y back (fun _ i => s.chain.left i back)
  exact ⟨g.roots.remove_one left (c.1 0),ends.remove_one right (fun i => c.1 i n)⟩

def Listing (h : Nat) (P : Nat → Prop) (u : Word Nat) :=
  Padded 0 h u ∧ Unique u 0 h ∧ ∀ x, Occurs u 0 h x ↔ P x

theorem counts_listing {P : Nat → Prop} (c : Counts P h) :
    Counts (Listing h P) (fact h) := by
  obtain ⟨xs,nd,mem,len⟩ := c
  exact (counts_orders 0 xs nd len).congr (by intro f; simp [Listing,Orders,mem])

theorem Listing.index {P : Nat → Prop} {i : Nat}
    (g : Listing h P u) (hi : i<h) : P (u i) :=
  (g.2.2 _).mp ⟨i,by omega,hi,rfl⟩

theorem Listing.find {P : Nat → Prop} {x : Nat}
    (g : Listing h P u) (e : P x) : ∃ i, i<h ∧ u i=x := by
  obtain ⟨i,_,lt,eq⟩ := (g.2.2 x).mpr e
  exact ⟨i,lt,eq⟩

theorem counts_cartesian {X Y : Type} {P : X → Prop} {Q : Y → Prop} {b c : Nat}
    (p : Counts P b) (q : Counts Q c) :
    Counts (fun z : X × Y => P z.1 ∧ Q z.2) (b*c) := by
  apply p.fibres Prod.fst (fun _ g => g.1)
  intro x hx
  apply q.transport (fun y => (x,y))
  · exact fun _ hy => ⟨⟨hx,hy⟩,rfl⟩
  · exact fun _ _ _ _ e => congrArg Prod.snd e
  rintro ⟨a',b'⟩ ⟨⟨_,g⟩,eq⟩
  exact ⟨b',g,Prod.ext eq.symm rfl⟩

def Decorations (n h : Nat) (Z E : Diagram) (d : Word Nat × Word Nat) :=
  Listing h (Residue Z E 0) d.1 ∧ Listing h (fun i => Residue Z E i n) d.2

theorem Slots.decoration_count (s : Slots n h r Z L R) (ha : Rainbow a 0 (h+1))
    (g : ArcGraph n (h+1) E) (c : ArcCover Z E) :
    Counts (Decorations n h Z E) (fact h * fact h) := by
  obtain ⟨l,b⟩ := s.residual_counts ha g c
  exact counts_cartesian (counts_listing l) (counts_listing b)

#print axioms terminal_arcs
#print axioms Counts.remove_one
#print axioms Slots.residual_counts
#print axioms counts_listing
#print axioms Listing.index
#print axioms Listing.find
#print axioms counts_cartesian
#print axioms Slots.decoration_count
end RainbowWindow
