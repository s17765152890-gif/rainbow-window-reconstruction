import Orders

namespace RainbowWindow
variable {α : Type} {a w : Word α} {k d : Nat}

/-- The shift test with only injectivity of the incoming d letters
assumed in the reverse direction. -/
theorem hit_short_iff (hw : Rainbow w 0 k) (hd : d ≤ k) :
    Hit k d w ↔ Unique w k (k+d) ∧ SameColors w 0 d k (k+d) := by
  constructor
  · intro h
    exact ⟨fun i j il ih jl jh he => h.2 i j (by omega) (by omega)
      (by omega) (by omega) he,
      (rainbow_shift_iff (Nat.le_refl _) hd hw h.2).mp h⟩
  · rintro ⟨hu,hc⟩
    have cross (i j : Nat) (il : d ≤ i) (ih : i < k) (jl : k ≤ j) (jh : j < d+k)
        (he : w i = w j) : False := by
      obtain ⟨p,pl,ph,hp⟩ := (hc (w j)).mpr ⟨j,jl,by omega,rfl⟩
      have := hw.2 i p (by omega) ih pl (by omega) (he.trans hp.symm)
      omega
    have un : Unique w d (d+k) := by
      intro i j il ih jl jh he
      by_cases hi : i < k
      · by_cases hj : j < k
        · exact hw.2 i j (by omega) hi (by omega) hj he
        · exact False.elim (cross _ _ il hi (by omega) jh he)
      by_cases hj : j < k
      · exact False.elim (cross _ _ jl hj (by omega) ih he.symm)
      · exact hu i j (by omega) (by omega) (by omega) (by omega) he
    exact (rainbow_shift_iff (Nat.le_refl _) hd hw un).mpr hc

theorem hit_iff_orders (ha : Rainbow a 0 k) (hf : Front a k w) (hd : d ≤ k) :
    Hit k d w ↔ Orders (letters a d) d (shift k w) := by
  rw [hit_short_iff (front_hit ha hf) hd,Orders,offset_unique]
  have source (x : α) : Occurs w 0 d x ↔ x ∈ letters a d := by
    rw [letters_mem]
    constructor
    · rintro ⟨i,il,ih,he⟩
      exact ⟨i,il,ih,(hf i (by omega)).symm.trans he⟩
    · rintro ⟨i,il,ih,he⟩
      exact ⟨i,il,ih,(hf i (by omega)).trans he⟩
  exact and_congr Iff.rfl
    ⟨fun h x => (offset_occurs w k d x).trans ((h x).symm.trans (source x)),
     fun h x => (source x).trans ((h x).symm.trans (offset_occurs w k d x))⟩

theorem allCount_short (ha : Rainbow a 0 k) (hd : d ≤ k) :
    allCount a k d = fact d := by
  have t := counts_suffix a k (P := Orders (letters a d) d)
    (counts_orders (a 0) (letters a d) (letters_nodup ha.2 hd) (by simp [letters]))
  apply (counts_all ha ha (a 0) d).unique
  apply t.congr
  intro w
  exact ⟨fun h => ⟨h.1,h.2.1,(hit_iff_orders ha h.2.1 hd).mpr h.2.2⟩,
         fun h => ⟨h.1,h.2.1,(hit_iff_orders ha h.2.1 hd).mp h.2.2⟩⟩

/-- With disjoint windows, the left one need not even be rainbow. -/
theorem counts_disjoint (ha : Rainbow a 0 k) (b : Word α) (c : α) :
    Counts (ExtendsFrom c b k k (Hit k k)) (fact k) := by
  have t := counts_suffix b k (P := Orders (letters a k) k)
    (counts_orders c (letters a k) (letters_nodup ha.2 (Nat.le_refl _))
      (by simp [letters]))
  apply t.congr
  intro w
  have hr : Orders (letters a k) k (shift k w) ↔ Hit k k w := by
    have hh : Orders (letters a k) k (shift k w) ↔ Hit k 0 (shift k w) := by
      simp only [Hit,Nat.zero_add,Rainbow,Orders,letters_mem]
      exact ⟨fun h => ⟨fun x => (h.2 x).mpr (ha.1 x),h.1⟩,
        fun h => ⟨h.2,fun x => iff_of_true (h.1 x) (ha.1 x)⟩⟩
    exact hh.trans (hit_shift k k 0 w)
  exact and_congr Iff.rfl (and_congr Iff.rfl hr)

theorem allCount_long (ha : Rainbow a 0 k) (hd : k ≤ d) :
    allCount a k d = fact k * k^(d-k) := by
  have t := counts_extend (Q := Hit k k) (fun _ _ _ => Iff.rfl)
    (counts_extensions (frame_counts ha) (a 0) a k (d-k))
    (fun u _ => counts_disjoint ha (shift (d-k) u) (a 0))
  have e : d-k+k = d := by omega
  rw [e,Nat.mul_comm] at t
  apply (counts_all ha ha (a 0) d).unique
  apply t.congr
  intro w
  have h := hit_shift k (d-k) k w
  rw [e] at h
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun hv => h.mp hv.2,fun hv => ⟨trivial,h.mpr hv⟩⟩)

theorem allCount_formula (ha : Rainbow a 0 k) (d : Nat) :
    allCount a k d = if d ≤ k then fact d else fact k * k^(d-k) := by
  split
  · exact allCount_short ha (by omega)
  · exact allCount_long ha (by omega)

#print axioms hit_short_iff
#print axioms hit_iff_orders
#print axioms allCount_short
#print axioms counts_disjoint
#print axioms allCount_long
#print axioms allCount_formula
end RainbowWindow
