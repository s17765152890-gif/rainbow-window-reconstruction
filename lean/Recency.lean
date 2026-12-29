import OrbitCount

/-!
Recency ranks are numbered from the least recent letter, starting at zero.
An input rank at index i specifies the letter at absolute position k+i.
-/
namespace RainbowWindow
variable {α : Type} {a w : Word α} {k j t h i : Nat} {r : Nat → Nat}

/-- Remove rank t and place it last. Only ranks below k are read. -/
def moveIndex (k t i : Nat) : Nat :=
  if i+1 = k then t else if i < t then i else i+1

def move (a : Word α) (k t : Nat) : Word α := fun i => a (moveIndex k t i)

theorem move_lt (ht : t < k) (hi : i < k) : moveIndex k t i < k := by
  unfold moveIndex
  split
  · exact ht
  · split <;> omega

theorem move_injective (he : moveIndex k t i = moveIndex k t j) : i = j := by
  unfold moveIndex at he
  split at he <;> split at he <;> try split at he <;> try split at he
  all_goals omega

theorem move_surjective (ht : t < k) (hi : i < k) :
    ∃ p, p < k ∧ moveIndex k t p = i := by
  by_cases he : i=t
  · exact ⟨k-1,by omega,by simp [moveIndex,show k-1+1=k by omega,he]⟩
  by_cases hs : i<t
  · exact ⟨i,hi,by simp [moveIndex,show i+1≠k by omega,hs]⟩
  · exact ⟨i-1,by omega,by simp [moveIndex, show i-1+1=i by omega,show ¬i-1<t by omega,
       show i≠k by omega]⟩

theorem move_frame (ha : Rainbow a 0 k) (ht : t<k) : Rainbow (move a k t) 0 k := by
  constructor
  · intro x
    obtain ⟨i,_,hi,hx⟩ := ha.1 x
    obtain ⟨p,hp,he⟩ := move_surjective ht hi
    exact ⟨p,by omega,hp,by simpa [move,he] using hx⟩
  · intro i j _ hi _ hj he
    exact move_injective (ha.2 _ _ (Nat.zero_le _) (move_lt ht hi)
      (Nat.zero_le _) (move_lt ht hj) he)

/-- The last k-h letters are the distinct suffix of the current window.
When h is positive it cannot be extended one step to the left. -/
def Aligned (w a : Word α) (k j h : Nat) : Prop :=
  h < k ∧ Rainbow a 0 k ∧
    (∀ i, h ≤ i → i < k → w (j+i) = a i) ∧
    (0 < h → ∃ i, h ≤ i ∧ i < k ∧ w (j+(h-1)) = w (j+i))

theorem Aligned.hit_iff (hs : Aligned w a k j h) : Hit k j w ↔ h=0 := by
  obtain ⟨hk,ha,tail,dup⟩ := hs
  constructor
  · intro hit
    by_cases hz : h=0
    · exact hz
    obtain ⟨i,hi,hl,he⟩ := dup (by omega)
    have := hit.2 (j+(h-1)) (j+i) (by omega) (by omega) (by omega) (by omega) he
    omega
  · intro hz
    apply (hit_shift k j 0 w).mp
    simpa [Hit] using front_hit ha (w := shift j w) (fun i hi => tail i (by omega) hi)

theorem Aligned.step (hs : Aligned w a k j h) (ht : t<k) (hw : w (j+k) = a t) :
    Aligned w (move a k t) k (j+1) (max (h-1) t) := by
  obtain ⟨hk,ha,tail,dup⟩ := hs
  refine ⟨by omega,move_frame ha ht,?_,?_⟩
  · intro i il ih
    by_cases e : i+1=k
    · simpa [move,moveIndex,e,show j+1+i=j+k by omega] using hw
    · simpa [move,moveIndex,e,show ¬ i<t by omega,show j+1+i=j+(i+1) by omega]
        using tail (i+1) (by omega) (by omega)
  · intro pos
    by_cases le : h ≤ t
    · refine ⟨k-1,by omega,by omega,?_⟩
      rw [show j+1+(max (h-1) t - 1)=j+t by omega,show j+1+(k-1)=j+k by omega]
      exact (tail _ le ht).trans hw.symm
    · obtain ⟨i,il,ih,he⟩ := dup (by omega)
      refine ⟨i-1,by omega,by omega,?_⟩
      rwa [show j+1+(max (h-1) t - 1)=j+(h-1) by omega,show j+1+(i-1)=j+i by omega]

def deck (a : Word α) (k : Nat) (r : Nat → Nat) : Nat → Word α
  | 0 => a
  | j+1 => move (deck a k r j) k (r j)

def play (a : Word α) (k : Nat) (r : Nat → Nat) : Word α :=
  fun i => if i<k then a i else deck a k r (i-k) (r (i-k))

def deficit (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => max (deficit r j - 1) (r j)

def Bounded (k n : Nat) (r : Nat → Nat) : Prop := ∀ i, i<n → r i < k

theorem play_new (a : Word α) (k : Nat) (r : Nat → Nat) (j : Nat) :
    play a k r (j+k) = deck a k r j (r j) := by
  simp [play, show ¬ j+k < k by omega]

theorem play_aligned (ha : Rainbow a 0 k) (hk : 0 < k) (hr : Bounded k j r) :
    Aligned (play a k r) (deck a k r j) k j (deficit r j) := by
  induction j with
  | zero =>
    exact ⟨hk,ha,fun i _ hi => by simp [play,hi,deck],fun h => by simp [deficit] at h⟩
  | succ j ih =>
    exact (ih (fun i hi => hr i (by omega))).step (hr j (by omega)) (play_new a k r j)

theorem deficit_le (r : Nat → Nat) (j b : Nat) :
    deficit r j ≤ b ↔ ∀ i, i < j → i + r i < j+b := by
  induction j generalizing b with
  | zero => simp [deficit]
  | succ j ih =>
    rw [deficit]
    constructor
    · intro h i hi
      by_cases g : i<j
      · have := (ih (b+1)).mp (by omega) i g
        omega
      · rw [show i = j by omega]
        omega
    · intro h
      have last := h j (by omega)
      have prev : deficit r j ≤ b+1 :=
        (ih (b+1)).mpr (fun i hi => by have := h i (by omega); omega)
      omega

/-- Rank i covers precisely starts i+1 through i+r_i. A start is
rainbow exactly when no such interval covers it. -/
def Clear (r : Nat → Nat) (j : Nat) := ∀ i, i < j → i + r i < j

theorem play_hit_iff (ha : Rainbow a 0 k) (hk : 0<k) (hr : Bounded k j r) :
    Hit k j (play a k r) ↔ Clear r j := by
  rw [(play_aligned ha hk hr).hit_iff]
  simpa [Clear] using deficit_le r j 0

#print axioms move_lt
#print axioms move_injective
#print axioms move_surjective
#print axioms move_frame
#print axioms Aligned.hit_iff
#print axioms Aligned.step
#print axioms play_new
#print axioms play_aligned
#print axioms deficit_le
#print axioms play_hit_iff
end RainbowWindow
