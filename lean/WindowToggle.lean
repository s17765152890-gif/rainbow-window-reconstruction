import ActiveWindows

namespace RainbowWindow
variable {α : Type} {a w v : Word α} {k j i p : Nat} {f : α → α}

def Bij (f : α → α) := (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

noncomputable def exchange (x y z : α) : α := by
  classical
  exact if z=x then y else if z=y then x else z

theorem exchange_left (x y : α) : exchange x y x = y := by simp [exchange]

theorem exchange_right (x y : α) : exchange x y y = x := by
  by_cases e : y=x <;> simp [exchange,e]

theorem exchange_twice (x y z : α) : exchange x y (exchange x y z) = z := by
  by_cases h : z=x
  · rw [h,exchange_left,exchange_right]
  by_cases g : z=y
  · rw [g,exchange_right,exchange_left]
  simp [exchange,h,g]

theorem exchange_bij (x y : α) : Bij (exchange x y) :=
  ⟨fun u v h => (exchange_twice x y u).symm.trans
    ((congrArg (exchange x y) h).trans (exchange_twice x y v)),
   fun z => ⟨_,exchange_twice x y z⟩⟩

theorem exchange_natural (hf : Bij f) (x y z : α) :
    exchange (f x) (f y) (f z) = f (exchange x y z) := by
  by_cases h : z=x
  · subst z; rw [exchange_left,exchange_left]
  by_cases g : z=y
  · subst z; rw [exchange_right,exchange_right]
  simp [exchange,h,g,show f z ≠ f x from fun e => h (hf.1 _ _ e),
    show f z ≠ f y from fun e => g (hf.1 _ _ e)]

/-- Only the local identification of the two windows is required. -/
def Matches (f : α → α) (k j : Nat) (w v : Word α) :=
  ∀ i, j ≤ i → i < j+k → v i = f (w i)

theorem matches_distinct {m l : Nat} (hf : Bij f) (hm : Matches f k j w v)
    (lo : j ≤ l) (hi : l+m ≤ j+k) : DistinctAt m l w ↔ DistinctAt m l v := by
  constructor
  · intro hu i p il ih pl ph he
    rw [hm i (by omega) (by omega),hm p (by omega) (by omega)] at he
    exact hu i p il ih pl ph (hf.1 _ _ he)
  · intro hu i p il ih pl ph he
    apply hu i p il ih pl ph
    rw [hm i (by omega) (by omega),hm p (by omega) (by omega),he]

theorem matches_active (hk : 2 ≤ k) (hf : Bij f) (hm : Matches f k j w v) :
    Active k j w ↔ Active k j v :=
  and_congr (matches_distinct hf hm (by omega) (by omega))
    (matches_distinct hf hm (by omega) (by omega))

theorem matches_hit (hf : Bij f) (hm : Matches f k j w v) : Hit k j w ↔ Hit k j v :=
  (rainbow_relabel f hf.1 hf.2 w j (j+k)).symm.trans
    (rainbow_congr (fun i il ih => (hm i il ih).symm))

theorem matches_partner (ha : Rainbow a 0 k) (hk : 2 ≤ k) (hf : Bij f)
    (hm : Matches f k j w v) : partner k j v = f (partner k j w) := by
  by_cases h : Active k j w
  · have hv := (matches_active hk hf hm).mp h
    apply (active_partner ha hk hv).unique _ hk
    apply (matches_hit (j:=j) (k:=k) (w := fun i =>
      if i=j+(k-1) then partner k j w else w i) hf ?_).mp (active_partner ha hk h)
    intro i il ih
    by_cases e : i=j+(k-1)
    · simp [e]
    · simp [e,hm i il ih]
  · have hv : ¬ Active k j v := fun g => h ((matches_active hk hf hm).mpr g)
    rw [inactive_partner h,inactive_partner hv,hm j (by omega) (by omega)]

noncomputable def flipLetters (k j : Nat) (w : Word α) :=
  exchange (w j) (partner k j w)

/-- Exchange the first letter with the missing letter on the suffix.
If the window is inactive the two letters coincide and nothing changes. -/
noncomputable def toggle (k j : Nat) (w : Word α) : Word α :=
  fun i => if i ≤ j then w i else flipLetters k j w (w i)

theorem flip_natural (ha : Rainbow a 0 k) (hk : 2 ≤ k) (hf : Bij f)
    (hm : Matches f k j w v) (z : α) :
    flipLetters k j v (f z) = f (flipLetters k j w z) := by
  unfold flipLetters
  rw [matches_partner ha hk hf hm,hm j (by omega) (by omega),exchange_natural hf]

theorem toggle_inactive (h : ¬ Active k j w) : toggle k j w = w := by
  funext i
  by_cases he : w i = w j <;> simp [toggle,flipLetters,inactive_partner h,exchange,he]

/-- The middle of an active window contains neither exchanged letter. -/
theorem toggle_prefix (ha : Rainbow a 0 k) (hk : 2 ≤ k) (w : Word α)
    (hi : i < j+(k-1)) : toggle k j w i = w i := by
  by_cases active : Active k j w
  · by_cases il : i ≤ j
    · exact if_pos il
    have hx : w i ≠ w j := by
      intro e
      have := active.1 i j (by omega) hi (by omega) (by omega) e
      omega
    have hy : w i ≠ partner k j w :=
      fun e => (active_partner ha hk active).missing hk ⟨i,by omega,hi,e⟩
    simp [toggle,il,flipLetters,exchange,hx,hy]
  · rw [toggle_inactive active]

theorem toggle_active_self (ha : Rainbow a 0 k) (hk : 2 ≤ k) (j : Nat) (w : Word α) :
    Active k j (toggle k j w) ↔ Active k j w := by
  by_cases h : Active k j w
  · refine iff_of_true ⟨?_,?_⟩ h
    · intro i p il ih pl ph he
      rw [toggle_prefix ha hk _ ih,toggle_prefix ha hk _ ph] at he
      exact h.1 _ _ il ih pl ph he
    · intro i p il ih pl ph he
      simp only [toggle,if_neg (by omega : ¬ i≤j),if_neg (by omega : ¬ p≤j)] at he
      exact h.2 _ _ il ih pl ph ((exchange_bij _ _).1 _ _ he)
  · rw [toggle_inactive h]

theorem toggle_partner (ha : Rainbow a 0 k) (hk : 2 ≤ k) (j : Nat) (w : Word α) :
    partner k j (toggle k j w) = partner k j w := by
  by_cases h : Active k j w
  · have hv := (toggle_active_self ha hk j w).mpr h
    apply (active_partner ha hk hv).unique _ hk
    apply (rainbow_congr (lo:=j) (hi:=j+k)
      (v:=fun i => if i=j+(k-1) then partner k j w else w i) ?_).mpr
      (active_partner ha hk h)
    intro i il ih
    by_cases e : i=j+(k-1)
    · simp [e]
    · simp [e,toggle_prefix ha hk w (by omega : i<j+(k-1))]
  · rw [toggle_inactive h]

theorem toggle_twice (ha : Rainbow a 0 k) (hk : 2 ≤ k) (j : Nat) (w : Word α) :
    toggle k j (toggle k j w) = w := by
  have first : toggle k j w j = w j := by simp [toggle]
  have same : flipLetters k j (toggle k j w) = flipLetters k j w := by
    unfold flipLetters
    rw [first,toggle_partner ha hk]
  funext i
  by_cases hi : i ≤ j
  · simp [toggle,hi]
  · simp only [toggle,if_neg hi,same]
    exact exchange_twice _ _ _

theorem toggle_hit_self (ha : Rainbow a 0 k) (hk : 2 ≤ k) (h : Active k j w) :
    Hit k j (toggle k j w) ↔ ¬ Hit k j w := by
  have changed : toggle k j w (j+(k-1)) =
      exchange (w j) (partner k j w) (w (j+(k-1))) :=
    if_neg (by omega)
  have ne := partner_ne ha hk h
  rw [active_hit_iff ha hk ((toggle_active_self ha hk _ _).mpr h),
    active_hit_iff ha hk h,changed,show toggle k j w j=w j by simp [toggle]]
  rcases active_last ha hk h with e | e
  · simp [e,exchange_left,ne]
  · simp [e,exchange_right,ne]

#print axioms exchange_left
#print axioms exchange_right
#print axioms exchange_twice
#print axioms exchange_bij
#print axioms exchange_natural
#print axioms matches_distinct
#print axioms matches_active
#print axioms matches_hit
#print axioms matches_partner
#print axioms flip_natural
#print axioms toggle_inactive
#print axioms toggle_prefix
#print axioms toggle_active_self
#print axioms toggle_partner
#print axioms toggle_twice
#print axioms toggle_hit_self
end RainbowWindow
