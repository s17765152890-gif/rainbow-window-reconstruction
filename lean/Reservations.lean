import CoverWindows

namespace RainbowWindow
variable {α : Type} {H : Nat → Nat → Prop} {k m i u v p n : Nat} {a w : Word α}

def Releases (H : Nat → Nat → Prop) (p u : Nat) := H (p-1) u ∧ ¬ H p u

/-- H p u means that the letter chosen at u is set aside at p.
A release forces the earlier letter, after a reservation of length at least m. -/
structure Reservations (k m : Nat) (H : Nat → Nat → Prop) : Prop where
  before : ∀ {p u}, H p u → u<p
  between : ∀ {p u v}, H p u → u<v → v≤p → H v u
  single : ∀ {p u v}, Releases H p u → Releases H p v → u=v
  delay : ∀ {p u}, Releases H p u → u+m<p
  enumerate : ∀ p, ∃ xs : List Nat, xs.Nodup ∧ ∀ u, u ∈ xs ↔ H p u
  sparse : ∀ p (xs : List Nat), xs.Nodup → (∀ u, u ∈ xs → H p u) → xs.length<k

/-- A colour is free at p when no reservation through p uses it. -/
def FreeSlot (H : Nat → Nat → Prop) (w : Word α) (p : Nat) (x : α) :=
  ∀ u, H p u → w u ≠ x

theorem free_exists (ha : Rainbow a 0 k) (sp : Reservations k m H)
    (w : Word α) (p : Nat) : ∃ x, FreeSlot H w p x := by
  obtain ⟨xs,nd,h⟩ := sp.enumerate p
  have sparse := sp.sparse p xs nd (fun u hu => (h u).mp hu)
  obtain ⟨ys,ny,_,len⟩ := frame_counts ha
  apply Classical.byContradiction
  intro no
  have sub : ys ⊆ xs.map w := by
    intro x _
    apply Classical.byContradiction
    intro miss
    exact no ⟨x,fun u hu eq => miss (List.mem_map.mpr ⟨u,(h u).mpr hu,eq⟩)⟩
  have le := nodup_le_of_subset ny sub
  rw [List.length_map,len] at le
  omega

theorem least_witness (P : Nat → Prop) (p : Nat) (hp : P p) :
    ∃ i, P i ∧ ∀ j, j<i → ¬ P j := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases ex : ∃ j, j<p ∧ P j
    · obtain ⟨j,lt,h⟩ := ex
      exact ih j lt h
    exact ⟨p,hp,fun j lt h => ex ⟨j,lt,h⟩⟩

/-- Among free colours choose one unused on a longest suffix of the
past. Every available colour was seen since its last use. -/
theorem least_recent (w : Word α) (p : Nat) (P : α → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ i, i < p → w i = x → ∀ y, P y → Occurs w i p y := by
  let Q i := ∃ x, P x ∧ ¬ Occurs w i p x
  obtain ⟨y,hy⟩ := h
  obtain ⟨j,⟨x,hx,miss⟩,minimal⟩ := least_witness Q p ⟨y,hy,by
    rintro ⟨t,l,r,_⟩
    omega⟩
  refine ⟨x,hx,?_⟩
  intro i lt eq z hz
  have ne : ¬ j ≤ i := fun e => miss ⟨i,e,lt,eq⟩
  exact Classical.byContradiction (fun nz => minimal i (by omega) ⟨z,hz,nz⟩)

/-- The last condition only concerns repetitions close enough for a
single test to see both uses. -/
def Follows (m : Nat) (H : Nat → Nat → Prop) (w : Word α) (n : Nat) :=
  ∀ p, p < n → FreeSlot H w p (w p) ∧
    (∀ u, Releases H p u → w p = w u) ∧
    ∀ i, i<p → p<i+m → w i = w p →
      ∀ x, FreeSlot H w p x → Occurs w i p x

theorem released_free (sp : Reservations k m H) (h : Follows m H w p) (r : Releases H p u) :
    FreeSlot H w p (w u) := by
  intro v e
  have hu := sp.before r.1
  have hv := (sp.before e)
  by_cases eq : v=u
  · exact False.elim (r.2 (eq ▸ e))
  by_cases lt : v<u
  · exact (h u (by omega)).1 v (sp.between e lt (by omega))
  exact Ne.symm ((h v hv).1 u (sp.between r.1 (by omega) (by omega)))

theorem schedule_choice (ha : Rainbow a 0 k) (sp : Reservations k m H)
    (h : Follows m H w p) :
    ∃ x, FreeSlot H w p x ∧ (∀ u, Releases H p u → x=w u) ∧
      ∀ i, i<p → p<i+m → w i=x → ∀ y, FreeSlot H w p y → Occurs w i p y := by
  by_cases ex : ∃ u, Releases H p u
  · obtain ⟨u,r⟩ := ex
    refine ⟨w u,released_free sp h r,fun v s => congrArg w (sp.single r s),?_⟩
    intro i lt near eq
    have := sp.delay r
    exact False.elim ((h i lt).1 u (sp.between r.1 (by omega) (by omega)) eq.symm)
  obtain ⟨x,hx,recent⟩ := least_recent w p _ (free_exists ha sp w p)
  exact ⟨x,hx,fun u r => False.elim (ex ⟨u,r⟩),fun i lt _ => recent i lt⟩

theorem follows_exists (ha : Rainbow a 0 k) (sp : Reservations k m H) (n : Nat) :
    ∃ w : Word α, Follows m H w n := by
  induction n with
  | zero => exact ⟨a,fun p hp => by omega⟩
  | succ n ih =>
    obtain ⟨w,h⟩ := ih
    obtain ⟨x,free,release,recent⟩ := schedule_choice ha sp h
    let v := replaceAt w n x
    have before (i : Nat) (hi : i<n) : v i=w i := by simp [v,replaceAt,show i≠n by omega]
    have now : v n=x := by simp [v,replaceAt]
    have same (p : Nat) (le : p≤n) (y : α) :
        FreeSlot H v p y ↔ FreeSlot H w p y := by
      unfold FreeSlot
      exact forall_congr' fun u => forall_congr' fun e => by
        rw [before u (Nat.lt_of_lt_of_le (sp.before e) le)]
    have liftOcc (i p : Nat) (le : p≤n) (y : α) (e : Occurs w i p y) :
        Occurs v i p y := by
      obtain ⟨t,l,r,eq⟩ := e
      exact ⟨t,l,r,(before t (by omega)).trans eq⟩
    refine ⟨v,?_⟩
    intro p hp
    by_cases eq : p=n
    · subst p
      rw [now]
      refine ⟨(same n (by omega) _).mpr free,?_,?_⟩
      · intro u r
        have := sp.before r.1
        rw [before u (by omega)]
        exact release u r
      · intro i lt near e y hy
        rw [before i lt] at e
        exact liftOcc i n (by omega) y (recent i lt near e y ((same n (by omega) y).mp hy))
    have lt : p<n := by omega
    obtain ⟨fp,rp,gp⟩ := h p lt
    rw [before p lt]
    refine ⟨(same p (by omega) _).mpr fp,?_,?_⟩
    · intro u r
      have := sp.before r.1
      rw [before u (by omega)]
      exact rp u r
    · intro i il near e y hy
      rw [before i (by omega)] at e
      exact liftOcc i p (by omega) y (gp i il near e y ((same p (by omega) y).mp hy))

#print axioms free_exists
#print axioms least_witness
#print axioms least_recent
#print axioms released_free
#print axioms schedule_choice
#print axioms follows_exists
end RainbowWindow
