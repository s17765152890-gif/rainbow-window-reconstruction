import AlphabetSpectrum

/-!
Fibre size, existence and rigidity stated directly for first-cover arrays.
All counts are counts of equality diagrams, modulo one global permutation.
-/
namespace RainbowWindow
variable {α : Type} {a w : Word α} {A : Nat → Nat} {n k h r : Nat}
  {L R : Word Nat}

theorem infinite_jumps_iff (inf : ∀ i, i≤n → A i=n+1) :
    FirstCovers n A w ↔ ¬ OntoInterval w 0 n := by
  constructor
  · intro g hit
    have := (g.2 0 n (Nat.zero_le _) (Nat.le_refl _)).mp hit
    have := inf 0 (Nat.zero_le _)
    omega
  intro miss
  refine ⟨fun i hi => Nat.le_of_eq (inf i hi),?_⟩
  intro i j le last
  have := inf i (by omega)
  refine ⟨?_,fun low => by omega⟩
  intro e
  apply False.elim
  apply miss
  intro x
  obtain ⟨p,_,hi,eq⟩ := e x
  exact ⟨p,Nat.zero_le _,by omega,eq⟩

theorem infinite_jump_realizable (hk : 2≤k) (inf : ∀ i, i≤n → A i=n+1) :
    ∃ w : Word (Fin k), FirstCovers n A w := by
  refine ⟨fun _ => ⟨0,by omega⟩,(infinite_jumps_iff inf).mpr ?_⟩
  intro hit
  obtain ⟨_,_,_,e⟩ := hit ⟨1,by omega⟩
  have bad : (0 : Nat)=1 := congrArg Fin.val e
  omega

theorem infinite_jump_count (ha : Rainbow a 0 (h+1)) (inf : ∀ i, i≤n → A i=n+1) :
    Counts (Orbits n (fun w : Word α => FirstCovers n A w)) (total (h+1) (stirling n)) := by
  have eq : (fun w : Word α => FirstCovers n A w) =
      (fun w : Word α => ¬ OntoInterval w 0 n) :=
    funext fun _ => propext (infinite_jumps_iff inf)
  rw [eq]
  exact counts_all_failed ha n

theorem JumpShape.slots (q : JumpShape (h+1) n A) (hp : 0<h) (hit : A 0≤n) :
    ∃ r L R, Slots n h r (Frontier 0 n A) L R := by
  have := q.width 0 (Nat.zero_le _)
  apply slots_exist h (by omega) (q.chain 0)
  · intro i lt
    apply (q.failed (by omega : i+0≤i+1) lt).mpr
    have := q.width i (by omega)
    omega
  intro z
  have := z.2.2.1
  omega

theorem jump_diagonal (ha : Rainbow a 0 (h+1)) (q : JumpShape (h+1) n A)
    (s : Slots n h r (Frontier 0 n A) L R) :
    (∃ w : Word α, FirstCovers n A w) ↔
      ∀ i, i<r+h → arcBoard (Frontier 0 n A) L R i i := by
  rw [← matching_diagonal s.rect]
  constructor
  · rintro ⟨w,e⟩
    obtain ⟨p,g,_⟩ := s.from_word ha ((q.record ha (Nat.zero_le _)).mp e)
    exact ⟨p,g⟩
  rintro ⟨p,g⟩
  obtain ⟨w,e,_⟩ := s.to_word ha g
  exact ⟨w,(q.record ha (Nat.zero_le _)).mpr e⟩

theorem jump_permanent (ha : Rainbow a 0 (h+1)) (q : JumpShape (h+1) n A)
    (s : Slots n h r (Frontier 0 n A) L R) :
    Counts (MatrixPermutation (r+h) (arcBoard (Frontier 0 n A) L R))
      (orbitCount n (fun w : Word α => FirstCovers n A w) * (fact h * fact h)) := by
  have eq : (fun w : Word α => FirstCovers n A w) =
      (fun w : Word α => OntoInterval w 0 n ∧ FullRecord 0 n (Frontier 0 n A) w) := by
    funext w
    apply propext
    rw [q.record ha (Nat.zero_le _)]
    exact ⟨fun recw => ⟨s.full_onto recw,recw⟩,And.right⟩
  rw [eq]
  exact arc_permanent ha s

theorem jump_rigid_iff (ha : Rainbow a 0 (h+1)) (hp : 0<h)
    (q : JumpShape (h+1) n A) (s : Slots n h r (Frontier 0 n A) L R) :
    ((∃ w : Word α, FirstCovers n A w) ∧
      (∀ w v : Word α, FirstCovers n A w → FirstCovers n A v → Renamed n w v)) ↔
    ((∀ i, i<r+h → arcBoard (Frontier 0 n A) L R i i) ∧
      ∀ t, h≤t → t≤r → ¬ (arcBoard (Frontier 0 n A) L R (t-1) t ∧
        arcBoard (Frontier 0 n A) L R t (t-1))) := by
  simp only [q.record ha (Nat.zero_le _)]
  exact all_intervals_rigid_iff ha hp s

#print axioms infinite_jumps_iff
#print axioms infinite_jump_realizable
#print axioms infinite_jump_count
#print axioms JumpShape.slots
#print axioms jump_diagonal
#print axioms jump_permanent
#print axioms jump_rigid_iff
end RainbowWindow
