import WindowToggle

namespace RainbowWindow
variable {α : Type} {a w v : Word α} {k j i d : Nat} {f : α → α}

theorem matches_id : Bij (id : α → α) := ⟨fun _ _ h => h,fun x => ⟨x,rfl⟩⟩

theorem toggle_earlier (ha : Rainbow a 0 k) (hk : 2 ≤ k) (hi : i<j) (w : Word α) :
    Matches id k i w (toggle k j w) :=
  fun _ _ _ => toggle_prefix ha hk w (by omega)

theorem toggle_later (hi : j<i) (w : Word α) (k : Nat) :
    Matches (flipLetters k j w) k i w (toggle k j w) :=
  fun _ _ _ => if_neg (by omega)

/-- Every other window is identical up to a single renaming on it. -/
theorem toggle_other (ha : Rainbow a 0 k) (hk : 2 ≤ k) (ne : i ≠ j) (w : Word α) :
    ∃ f, Bij f ∧ Matches f k i w (toggle k j w) := by
  by_cases h : i<j
  · exact ⟨id,matches_id,toggle_earlier ha hk h w⟩
  · exact ⟨_,exchange_bij _ _,toggle_later (by omega : j<i) w k⟩

theorem toggle_hit_other (ha : Rainbow a 0 k) (hk : 2 ≤ k) (ne : i ≠ j) (w : Word α) :
    Hit k i (toggle k j w) ↔ Hit k i w := by
  obtain ⟨_,hf,hm⟩ := toggle_other ha hk ne w
  exact (matches_hit hf hm).symm

theorem toggle_active (ha : Rainbow a 0 k) (hk : 2 ≤ k) (i j : Nat) (w : Word α) :
    Active k i (toggle k j w) ↔ Active k i w := by
  by_cases e : i = j
  · subst i; exact toggle_active_self ha hk j w
  obtain ⟨_,hf,hm⟩ := toggle_other ha hk e w
  exact (matches_active hk hf hm).symm

theorem toggle_comm_of_lt (ha : Rainbow a 0 k) (hk : 2 ≤ k)
    (hij : i < j) (w : Word α) :
    toggle k i (toggle k j w) = toggle k j (toggle k i w) := by
  have left := toggle_earlier ha hk hij w
  have right := toggle_later hij w k
  have eq : flipLetters k i (toggle k j w) = flipLetters k i w :=
    funext (fun z => flip_natural ha hk matches_id left z)
  have sw : Bij (flipLetters k i w) := exchange_bij _ _
  funext p
  by_cases hp : p ≤ i
  · simp [toggle,hp,show p≤j by omega]
  by_cases hq : p ≤ j
  · simp only [toggle,if_neg hp,if_pos hq,eq]
  · simp only [toggle,if_neg hp,if_neg hq,eq]
    exact (flip_natural ha hk sw right (w p)).symm

/-- The toggles commute on labeled words, before quotienting. -/
theorem toggle_comm (ha : Rainbow a 0 k) (hk : 2 ≤ k) (i j : Nat) (w : Word α) :
    toggle k i (toggle k j w) = toggle k j (toggle k i w) := by
  by_cases e : i=j
  · subst i; rfl
  by_cases h : i<j
  · exact toggle_comm_of_lt ha hk h w
  · exact (toggle_comm_of_lt ha hk (by omega : j<i) w).symm

/-- Equivariance on the finite observation interval gives an involution on orbits. -/
theorem toggle_renamed (ha : Rainbow a 0 k) (hk : 2 ≤ k) (hj : j≤d)
    (h : Renamed (d+k) w v) :
    Renamed (d+k) (toggle k j w) (toggle k j v) := by
  obtain ⟨f,fi,fs,hf⟩ := h
  have hm : Matches f k j w v := fun p _ _ => (hf p (by omega)).symm
  refine ⟨f,fi,fs,?_⟩
  intro p hp
  by_cases le : p ≤ j
  · simp [toggle,le,hf p hp]
  · simp only [toggle,if_neg le,← hf p hp]
    exact (flip_natural ha hk ⟨fi,fs⟩ hm (w p)).symm

theorem active_renamed (hk : 2 ≤ k) (hj : j ≤ d) (h : Renamed (d+k) w v) :
    Active k j w ↔ Active k j v := by
  obtain ⟨f,fi,fs,hf⟩ := h
  exact matches_active hk ⟨fi,fs⟩ (fun p _ _ => (hf p (by omega)).symm)

/-- Two flanking hits make the middle site switchable, irrespective of
whether it currently hits. -/
theorem flanked_active (hk : 2 ≤ k) (hj : 0 < j) (left : Hit k (j-1) w)
    (right : Hit k (j+1) w) : Active k j w :=
  ⟨fun p q pl ph ql qh he => left.2 p q (by omega) (by omega) (by omega) (by omega) he,
   fun p q pl ph ql qh he => right.2 p q (by omega) (by omega) (by omega) (by omega) he⟩

#print axioms matches_id
#print axioms toggle_earlier
#print axioms toggle_later
#print axioms toggle_other
#print axioms toggle_hit_other
#print axioms toggle_active
#print axioms toggle_comm_of_lt
#print axioms toggle_comm
#print axioms toggle_renamed
#print axioms active_renamed
#print axioms flanked_active
end RainbowWindow
