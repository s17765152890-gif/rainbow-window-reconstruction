import EndpointCount

namespace RainbowWindow
variable {α : Type} {c : α} {a w u v : Word α} {k l r j n : Nat}

def backwards (c : α) (n : Nat) (w : Word α) : Word α :=
  fun i => if i < n then w (n-1-i) else c

theorem backwards_padded (c : α) (n : Nat) (w : Word α) :
    Padded c n (backwards c n w) :=
  fun i hi => by simp [backwards,Nat.not_lt.mpr hi]

theorem backwards_twice (h : Padded c n w) : backwards c n (backwards c n w) = w := by
  apply padded_ext (backwards_padded _ _ _) h
  intro i hi
  simp [backwards,hi,show n-1-i<n by omega,show n-1-(n-1-i) = i by omega]

theorem hit_backwards_one (c : α) (hj : j ≤ l) (h : Hit k (l-j) w) :
    Hit k j (backwards c (l+k) w) := by
  constructor
  · intro x
    obtain ⟨i,il,ih,he⟩ := h.1 x
    refine ⟨l+k-1-i,by omega,by omega,?_⟩
    simpa [backwards,show l+k-1-i<l+k by omega,show l+k-1-(l+k-1-i)=i by omega] using he
  · intro i t il ih tl th he
    simp only [backwards,if_pos (show i < l+k by omega),if_pos (show t < l+k by omega)] at he
    have := h.2 _ _ (by omega) (by omega) (by omega) (by omega) he
    omega

theorem hit_backwards (c : α) (hj : j ≤ l) (w : Word α) :
    Hit k j (backwards c (l+k) w) ↔ Hit k (l-j) w := by
  refine ⟨?_,hit_backwards_one c hj⟩
  intro h
  have hh := hit_backwards_one (k := k) (w := backwards c (l+k) w) c
    (by omega : l-j ≤ l) (by rwa [show l-(l-j)=j by omega])
  apply (hit_local (k := k) (by omega : l-j ≤ l) _ w ?_).mp hh
  intro i hi
  simp [backwards,hi,show l+k-1-i<l+k by omega,show l+k-1-(l+k-1-i)=i by omega]

theorem reverse_frame (ha : Rainbow a 0 k) (c : α) : Rainbow (backwards c k a) 0 k := by
  have t := hit_backwards (k := k) c (Nat.le_refl 0) a
  simpa [Hit] using (t.mpr (by simpa [Hit] using ha))

def LeftEnd (a : Word α) (k l : Nat) (w : Word α) : Prop :=
  Front a k (shift l w) ∧ ∀ j, j < l → ¬ Hit k j w

theorem left_local (a : Word α) (k l : Nat) : LocalOn (l+k) (LeftEnd a k l) := by
  intro u v eq
  have hf : Front a k (shift l u) ↔ Front a k (shift l v) :=
    ⟨fun h i hi => (eq (l+i) (by omega)).symm.trans (h i hi),
     fun h i hi => (eq (l+i) (by omega)).trans (h i hi)⟩
  exact and_congr hf
    ⟨fun h j hj hh => h j hj ((hit_local (Nat.le_of_lt hj) u v eq).mpr hh),
     fun h j hj hh => h j hj ((hit_local (Nat.le_of_lt hj) u v eq).mp hh)⟩

theorem left_reverse_iff (c : α) (a w : Word α) (k l : Nat) :
    LeftEnd a k l (backwards c (l+k) w) ↔
    Front (backwards c k a) k w ∧ Quiet k l w := by
  constructor
  · rintro ⟨front,bad⟩
    constructor
    · intro i hi
      have h := front (k-1-i) (by omega)
      simpa [shift,backwards,hi,show l+(k-1-i)<l+k by omega,
        show l+k-1-(l+(k-1-i)) = i by omega] using h
    · intro j hj he hh
      apply bad (l-j) (by omega)
      apply (hit_backwards c (by omega : l-j ≤ l) w).mpr
      rwa [show l-(l-j)=j by omega]
  · rintro ⟨front,bad⟩
    constructor
    · intro i hi
      have h := front (k-1-i) (by omega)
      simpa [shift,backwards,hi,show k-1-i<k by omega,show l+k-1-(l+i)=k-1-i by omega,
        show k-1-(k-1-i)=i by omega] using h
    · intro j hj hh
      exact bad (l-j) (by omega) (by omega) ((hit_backwards c (Nat.le_of_lt hj) w).mp hh)

theorem counts_left {b : Word α} (ha : Rainbow a 0 k) (hb : Rainbow b 0 k)
    (c : α) (l : Nat) :
    Counts (Closed c k l (LeftEnd b k l)) (tailCount a k l) := by
  have t := counts_quiet ha (reverse_frame hb c) c l
  apply t.transport (backwards c (l+k))
  · intro w hw
    exact ⟨backwards_padded _ _ _,(left_reverse_iff c b w k l).mpr hw.2⟩
  · intro u v hu hv he
    simpa only [backwards_twice hu.1,backwards_twice hv.1] using congrArg (backwards c (l+k)) he
  · intro w hw
    refine ⟨backwards c (l+k) w,⟨backwards_padded _ _ _,?_⟩,backwards_twice hw.1⟩
    apply (left_reverse_iff c b _ k l).mp
    rw [backwards_twice hw.1]
    exact hw.2

/-- All coordinates are absolute, including those before the first hit. -/
def ExactFlags (k l : Nat) (ds : List Nat) (r : Nat) (w : Word α) : Prop :=
  ∀ j, j ≤ l+(ds.sum+r) → (Hit k j w ↔ l ≤ j ∧ Marked ds (j-l))

theorem exact_anchor {ds : List Nat} (h : ExactFlags k l ds r w) : Hit k l w :=
  (h l (by omega)).mpr ⟨Nat.le_refl _,by simp [marked_zero]⟩

theorem exact_iff {ds : List Nat} (pos : ∀ d ∈ ds, 0 < d)
    (ha : Rainbow a 0 k) (r l : Nat) (w : Word α) :
    (LeftEnd a k l w ∧ itinerary k r ds (shift l w)) ↔
    (Front a k (shift l w) ∧ ExactFlags k l ds r w) := by
  constructor
  · rintro ⟨⟨fr,bad⟩,it⟩
    have h0 : Hit k 0 (shift l w) := by simpa [Hit] using front_hit ha fr
    have tail := (itinerary_iff pos h0 r).mp it
    refine ⟨fr,?_⟩
    intro j hj
    by_cases he : l ≤ j
    · have t := (hit_shift k l (j-l) w).symm.trans (tail (j-l) (by omega))
      simpa only [show l+(j-l) = j by omega,he,true_and] using t
    · simp [he,bad j (by omega)]
  · rintro ⟨fr,h⟩
    have h0 : Hit k 0 (shift l w) := by simpa [Hit] using front_hit ha fr
    refine ⟨⟨fr,?_⟩,(itinerary_iff pos h0 r).mpr ?_⟩
    · intro j hj hh
      have := ((h j (by omega)).mp hh).1
      omega
    · intro j hj
      apply (hit_shift k l j w).trans
      simpa only [show l ≤ l+j by omega,show l+j-l=j by omega,true_and] using h (l+j) (by omega)

/-- Full nonempty profile formula, with both boundary lengths free.
Each orbit has one word with the chosen order b at its first hit. -/
theorem counts_normalized_profile {b : Word α} (ha : Rainbow a 0 k)
    (hb : Rainbow b 0 k) (c : α) (l r : Nat)
    (ds : List Nat) (pos : ∀ d ∈ ds, 0 < d) :
    Counts (Closed c k (l+(ds.sum+r))
      (fun w => Front b k (shift l w) ∧ ExactFlags k l ds r w))
      (tailCount a k l * (gapProduct (returnCount a k) ds * tailCount a k r)) := by
  have t := counts_paste (Q := itinerary k r ds) (e := ds.sum+r)
    (left_local b k l) (counts_left ha hb c l)
    (fun _ hu => counts_itinerary ha (front_hit hb hu.2.1) c ds r)
  exact t.congr (fun w => and_congr Iff.rfl (exact_iff pos hb r l w))

#print axioms backwards_padded
#print axioms backwards_twice
#print axioms hit_backwards_one
#print axioms hit_backwards
#print axioms reverse_frame
#print axioms left_local
#print axioms left_reverse_iff
#print axioms counts_left
#print axioms exact_anchor
#print axioms exact_iff
#print axioms counts_normalized_profile
end RainbowWindow
