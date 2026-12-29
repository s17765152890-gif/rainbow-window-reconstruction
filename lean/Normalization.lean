import BoundaryCount

namespace RainbowWindow
variable {α : Type} {c : α} {a w u v : Word α} {k l r d n : Nat}

/-- Global renaming is imposed on every coordinate of the observed word. -/
def Renamed (n : Nat) (w v : Word α) : Prop :=
  ∃ f : α → α, (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y) ∧
    ∀ i, i < n → f (w i) = v i

theorem normalize_at (ha : Rainbow a 0 k) (hl : l ≤ d)
    (hw : Hit k l w) (c : α) :
    ∃ v, Padded c (d+k) v ∧ Front a k (shift l v) ∧ Renamed (d+k) w v ∧
      ∀ j, j ≤ d → (Hit k j w ↔ Hit k j v) := by
  obtain ⟨f,fi,fs,hm⟩ := window_bijection (hit_frame hw) ha
  let v := cut c (d+k) (fun i => f (w i))
  have h (i : Nat) (hi : i<d+k) : f (w i) = v i := by simp [v,cut,hi]
  refine ⟨v, cut_padded _ _ _, ?_, ⟨f,fi,fs,h⟩,?_⟩
  · intro i hi
    exact (h (l+i) (by omega)).symm.trans (hm i (Nat.zero_le _) hi)
  · intro j hj
    exact (rainbow_relabel f fi fs w j (j+k)).symm.trans
      (hit_local hj (fun i => f (w i)) v h)

theorem normalized_equal (ha : Rainbow a 0 k) (hl : l+k ≤ n)
    (pu : Padded c n u) (pv : Padded c n v)
    (hu : Front a k (shift l u)) (hv : Front a k (shift l v))
    (h : Renamed n u v) : u = v := by
  obtain ⟨f,_,_,hf⟩ := h
  have fix (x : α) : f x = x := by
    obtain ⟨i,_,hi,he⟩ := ha.1 x
    exact (congrArg f ((hu i hi).trans he).symm).trans
      ((hf (l+i) (by omega)).trans ((hv i hi).trans he))
  exact padded_ext pu pv (fun i hi => (fix _).symm.trans (hf i hi))

/-- Existence and uniqueness of the normalized representative of an
arbitrary word with a hit. Unused positions beyond n are not quotiented. -/
theorem unique_normal_form (ha : Rainbow a 0 k) (hl : l ≤ d)
    (hw : Hit k l w) (c : α) :
    ∃ v, Padded c (d+k) v ∧ Front a k (shift l v) ∧ Renamed (d+k) w v ∧
      (∀ j, j ≤ d → (Hit k j w ↔ Hit k j v)) ∧
      ∀ u, Padded c (d+k) u → Front a k (shift l u) → Renamed (d+k) w u → u = v := by
  obtain ⟨v,pv,hv,rv,flags⟩ := normalize_at ha hl hw c
  refine ⟨v,pv,hv,rv,flags,?_⟩
  intro u pu hu ru
  obtain ⟨f,_,_,hf⟩ := ru
  obtain ⟨g,_,_,hg⟩ := rv
  have same (x : α) : f x = g x := by
    obtain ⟨i,_,hi,hx⟩ := (hit_frame hw).1 x
    rw [← hx]
    exact (hf (l+i) (by omega)).trans
      ((hu i hi).trans ((hv i hi).symm.trans (hg (l+i) (by omega)).symm))
  apply padded_ext pu pv
  intro i hi
  exact (hf i hi).symm.trans ((same _).trans (hg i hi))

theorem counts_frames (ha : Rainbow a 0 k) (c : α) :
    Counts (fun b => Padded c k b ∧ Rainbow b 0 k) (fact k) := by
  apply (counts_orders c (letters a k) (letters_nodup ha.2 (Nat.le_refl _))
    (by simp [letters] : (letters a k).length=k)).congr
  intro b
  simp only [Orders,letters_mem,Rainbow]
  exact and_congr Iff.rfl ⟨fun h => ⟨fun x => (h.2 x).mpr (ha.1 x),h.1⟩,
    fun h => ⟨h.2,fun x => iff_of_true (h.1 x) (ha.1 x)⟩⟩

theorem counts_by_frame {P : Word α → Prop} (ha : Rainbow a 0 k)
    (hit : ∀ w, P w → Hit k l w)
    (hcount : ∀ b, Rainbow b 0 k →
      Counts (Closed c k d (fun w => Front b k (shift l w) ∧ P w)) n) :
    Counts (Closed c k d P) (fact k*n) := by
  apply (counts_frames ha c).fibres (fun w => cut c k (shift l w))
  · intro w hw
    exact ⟨cut_padded _ _ _,front_hit (hit_frame (hit w hw.2))
      (fun i hi => by simp [cut,hi])⟩
  intro b hb
  apply (hcount b hb.2).congr
  intro w
  constructor
  · rintro ⟨pad,fr,h⟩
    refine ⟨⟨pad,h⟩,padded_ext (cut_padded _ _ _) hb.1 ?_⟩
    intro i hi
    simpa [cut,hi] using fr i hi
  · rintro ⟨⟨pad,h⟩,eq⟩
    refine ⟨pad,?_,h⟩
    intro i hi
    simpa [cut,hi] using congrFun eq i

theorem counts_labeled_profile (ha : Rainbow a 0 k) (c : α) (l r : Nat)
    (ds : List Nat) (pos : ∀ d ∈ ds, 0 < d) :
    Counts (Closed c k (l+(ds.sum+r)) (ExactFlags k l ds r))
      (fact k * (tailCount a k l * (gapProduct (returnCount a k) ds * tailCount a k r))) :=
  counts_by_frame ha (fun _ h => exact_anchor h)
    (fun _ hb => counts_normalized_profile ha hb c l r ds pos)

theorem counts_endpoint_product (ha : Rainbow a 0 k) (c : α) (ds : List Nat)
    (pos : ∀ d ∈ ds, 0 < d) :
    Counts (Closed c k ds.sum
      (fun w => Front a k w ∧ ∀ j, j ≤ ds.sum → (Hit k j w ↔ Marked ds j)))
      (gapProduct (returnCount a k) ds) := by
  have h := counts_normalized_profile ha ha c 0 0 ds pos
  have zs (w : Word α) : shift 0 w = w := funext (fun i => by simp [shift])
  simpa [ExactFlags,zs,tailCount_zero ha] using h

#print axioms normalize_at
#print axioms normalized_equal
#print axioms unique_normal_form
#print axioms counts_frames
#print axioms counts_by_frame
#print axioms counts_labeled_profile
#print axioms counts_endpoint_product
end RainbowWindow
