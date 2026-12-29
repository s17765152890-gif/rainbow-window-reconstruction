import ArcPermanent

namespace RainbowWindow
variable {α : Type} {n h r i j : Nat} {Z : Diagram} {L R p q : Word Nat} {a w v : Word α}

theorem fact_positive (h : Nat) : 0<fact h := by
  induction h with
  | zero => simp [fact]
  | succ h ih => exact Nat.mul_pos (by omega) ih

theorem Slots.full_onto (s : Slots n h r Z L R) (recw : FullRecord 0 n Z w) :
    OntoInterval w 0 n :=
  (recw 0 n (by omega) (by omega)).mpr s.excludes

theorem Slots.from_word (s : Slots n h r Z L R) (ha : Rainbow a 0 (h+1))
    (recw : FullRecord 0 n Z w) :
    ∃ p, BoardMatch (r+h) (arcBoard Z L R) p ∧ Project Z L R (r+h) p=Arc n w := by
  have c := (full_record_arcs s.chain).mp recw
  have g := arc_graph ha (s.full_onto recw)
  have pos := Nat.mul_pos (fact_positive h) (fact_positive h)
  obtain ⟨p,perm,e⟩ := (s.project_multiplicity ha g c).pos_iff.mp pos
  exact ⟨p,perm.2,e⟩

theorem Slots.to_word (s : Slots n h r Z L R) (ha : Rainbow a 0 (h+1))
    (g : BoardMatch (r+h) (arcBoard Z L R) p) :
    ∃ w : Word α, FullRecord 0 n Z w ∧ Arc n w=Project Z L R (r+h) p := by
  obtain ⟨w,_,recd,eq⟩ := (arc_inverse ha s.chain).mpr ⟨s.project_graph g,project_cover g⟩
  exact ⟨w,recd,eq⟩

theorem Slots.middle_cell (s : Slots n h r Z L R)
    (g : BoardMatch (r+h) (arcBoard Z L R) p) (lo : h≤i) (hi : i<r+h) (hj : j<r) :
    Project Z L R (r+h) p (L i) (R j) ↔ p i=j := by
  have pos : 0<L i := Nat.pos_of_ne_zero (fun z => by
    have := (s.zero _ hi).mp z; omega)
  have lt : R j<n := by
    have := s.rb j (by omega)
    by_cases eq : R j=n
    · have := (s.last j (by omega)).mp eq; omega
    omega
  constructor
  · rintro (z|⟨u,hu,l,e⟩)
    · exact False.elim (s.left_free i hi pos _ z)
    have iu := s.linj _ _ hi hu pos l.symm
    subst u
    exact (s.rinj j _ (by omega) (g.below i hi) lt e.symm).symm
  intro e
  exact .inr ⟨i,hi,rfl,congrArg R e⟩

theorem Slots.interior_arc {x y : Nat} (s : Slots n h r Z L R)
    (g : BoardMatch (r+h) (arcBoard Z L R) p)
    (same : SameInterior h r p q) (pos : 0<x) (lt : y<n)
    (e : Project Z L R (r+h) p x y) : Project Z L R (r+h) q x y := by
  rcases e with z|⟨i,hi,rfl,rfl⟩
  · exact .inl z
  have lo : h≤i := by
    by_cases h' : i<h
    · have := (s.zero i hi).mpr h'; omega
    omega
  have jlt : p i<r := by
    by_cases ge : r≤p i
    · have := (s.last _ (g.below i hi)).mpr ge; omega
    omega
  have eq := (same i (p i) lo hi jlt).mp rfl
  exact .inr ⟨i,hi,rfl,congrArg R eq⟩

theorem Slots.rigidity (s : Slots n h r Z L R) (ha : Rainbow a 0 (h+1)) :
    (∀ w v : Word α, FullRecord 0 n Z w → FullRecord 0 n Z v → Renamed n w v) ↔
    FixedInterior h r (arcBoard Z L R) := by
  constructor
  · intro rigid p q g f i j lo hi hj
    obtain ⟨w,rw',we⟩ := s.to_word ha g
    obtain ⟨v,rv,ve⟩ := s.to_word ha f
    have eq := (arc_orbit n w v).mpr (renamed_iff_diagram.mp (rigid _ _ rw' rv))
    rw [we,ve] at eq
    rw [← s.middle_cell g lo hi hj,← s.middle_cell f lo hi hj,eq]
  intro fixed w v rw' rv
  obtain ⟨p,g,we⟩ := s.from_word ha rw'
  obtain ⟨q,f,ve⟩ := s.from_word ha rv
  apply renamed_iff_internal_arcs.mpr
  intro i j hj
  rw [← we,← ve]
  exact ⟨s.interior_arc g (fixed _ _ g f) (by omega) hj,
    s.interior_arc f (fixed _ _ f g) (by omega) hj⟩

/-- Linear-time test from sorted slots. Existence is part of the left
side, so an impossible record is never counted as rigid. -/
theorem all_intervals_rigid_iff (ha : Rainbow a 0 (h+1)) (hp : 0<h)
    (s : Slots n h r Z L R) :
    ((∃ w : Word α, FullRecord 0 n Z w) ∧
      (∀ w v : Word α, FullRecord 0 n Z w → FullRecord 0 n Z v → Renamed n w v)) ↔
    ((∀ i, i<r+h → arcBoard Z L R i i) ∧
      ∀ t, h≤t → t≤r → ¬ (arcBoard Z L R (t-1) t ∧ arcBoard Z L R t (t-1))) := by
  rw [s.rigidity ha]
  have feasible : (∃ w : Word α, FullRecord 0 n Z w) ↔
      ∃ p, BoardMatch (r+h) (arcBoard Z L R) p := by
    constructor
    · rintro ⟨w,rw'⟩
      obtain ⟨p,g,_⟩ := s.from_word ha rw'
      exact ⟨p,g⟩
    rintro ⟨p,g⟩
    obtain ⟨w,h',_⟩ := s.to_word ha g
    exact ⟨w,h'⟩
  rw [feasible,matching_diagonal s.rect]
  apply and_congr_right
  intro diag
  have hr : h≤r := by
    by_cases lt : r<h
    · have z := (s.zero r (by omega)).mpr lt
      have t := (s.last r (by omega)).mpr (Nat.le_refl r)
      have a' := s.real_row t (diag r (by omega))
      omega
    omega
  exact fixed_interior_iff s.rect hp hr ((matching_diagonal s.rect).mpr diag)

#print axioms fact_positive
#print axioms Slots.full_onto
#print axioms Slots.from_word
#print axioms Slots.to_word
#print axioms Slots.middle_cell
#print axioms Slots.interior_arc
#print axioms Slots.rigidity
#print axioms all_intervals_rigid_iff
end RainbowWindow
