import BlockCounting

namespace RainbowWindow
variable {α : Type} {c : α} {a b w : Word α} {k d e n : Nat} {P : Word α → Prop}

/-- The property sees only the indicated finite list of hit flags. -/
def ProfileOnly (k d : Nat) (P : Word α → Prop) : Prop :=
  ∀ u v, (∀ j, j ≤ d → (Hit k j u ↔ Hit k j v)) → (P u ↔ P v)

theorem ProfileOnly.localOn (h : ProfileOnly k d P) : LocalOn (d+k) P :=
  fun u v eq => h u v (fun _ hj => hit_local hj u v eq)

/-- Renaming on the actual word and repadding transports all profile
counts between two prescribed rainbow orders, even if the pad changes. -/
theorem counts_relabel (ha : Rainbow a 0 k) (hb : Rainbow b 0 k)
    (h : ProfileOnly k d P) (hc : Counts (ExtendsFrom c a k d P) n) (c' : α) :
    Counts (ExtendsFrom c' b k d P) n := by
  obtain ⟨f,fi,fs,hm⟩ := window_bijection ha hb
  let rename (u : Word α) := cut c' (d+k) (fun i => f (u i))
  have flag (u : Word α) : P (rename u) ↔ P u := by
    apply h
    intro j hj
    exact (hit_local (k := k) hj (rename u) (fun i => f (u i))
      (fun i hi => by simp [rename,cut,hi])).trans (rainbow_relabel f fi fs u j (j+k))
  apply hc.transport rename
  · intro u hu
    refine ⟨cut_padded _ _ _, ?_, (flag u).mpr hu.2.2⟩
    intro i hi
    simp [rename,cut,show i < d+k by omega,hu.2.1 i hi,hm i (Nat.zero_le _) hi]
  · intro u v hu hv he
    apply padded_ext hu.1 hv.1
    intro i hi
    apply fi
    simpa only [rename,cut,if_pos hi] using congrFun he i
  · intro v hv
    let g (x : α) := Classical.choose (fs x)
    have fg (x : α) : f (g x) = x := Classical.choose_spec (fs x)
    let u := cut c (d+k) (fun i => g (v i))
    have hren : rename u = v := by
      apply padded_ext (cut_padded _ _ _) hv.1
      intro i hi
      simp [rename,u,cut,hi,fg]
    refine ⟨u, ⟨cut_padded _ _ _, ?_, (flag u).mp (hren.symm ▸ hv.2.2)⟩,hren⟩
    intro i hi
    apply fi
    simp [u,cut,show i < d+k by omega,fg,hv.2.1 i hi,hm i (Nat.zero_le _) hi]

/-- An actual first positive return. Start zero is specified separately. -/
def First (k d : Nat) (w : Word α) : Prop :=
  0 < d ∧ Hit k d w ∧ ∀ j, 0 < j → j < d → ¬ Hit k j w

/-- A terminal stretch with no further hit. -/
def Quiet (k r : Nat) (w : Word α) : Prop :=
  ∀ j, 0 < j → j ≤ r → ¬ Hit k j w

theorem first_profile (k d : Nat) : ProfileOnly k d (First (α := α) k d) := by
  intro u v eq
  unfold First
  refine and_congr Iff.rfl (and_congr (eq d (by omega)) ?_)
  exact ⟨fun h j hj he t => h j hj he ((eq _ (by omega)).mpr t),
         fun h j hj he t => h j hj he ((eq _ (by omega)).mp t)⟩

theorem quiet_profile (k r : Nat) : ProfileOnly k r (Quiet (α := α) k r) := by
  intro u v eq
  exact ⟨fun h j hj he t => h j hj he ((eq _ he).mpr t),
         fun h j hj he t => h j hj he ((eq _ he).mp t)⟩

/-- A, F and B in the paper. They count finite extensions, not abstract
coefficients chosen to satisfy a recurrence. -/
noncomputable def allCount (a : Word α) (k d : Nat) :=
  sizeOfSet (ExtendsFrom (a 0) a k d (Hit k d))

noncomputable def returnCount (a : Word α) (k d : Nat) :=
  sizeOfSet (ExtendsFrom (a 0) a k d (First k d))

noncomputable def tailCount (a : Word α) (k r : Nat) :=
  sizeOfSet (ExtendsFrom (a 0) a k r (Quiet k r))

theorem counts_all (ha : Rainbow a 0 k) (hb : Rainbow b 0 k) (c : α) (d : Nat) :
    Counts (ExtendsFrom c b k d (Hit k d)) (allCount a k d) :=
  counts_relabel ha hb (fun _ _ eq => eq d (Nat.le_refl _))
    (counts_block ha (a 0) d (Hit k d)) c

theorem counts_first (ha : Rainbow a 0 k) (hb : Rainbow b 0 k) (c : α) (d : Nat) :
    Counts (ExtendsFrom c b k d (First k d)) (returnCount a k d) :=
  counts_relabel ha hb (first_profile k d) (counts_block ha (a 0) d _) c

theorem counts_quiet (ha : Rainbow a 0 k) (hb : Rainbow b 0 k) (c : α) (r : Nat) :
    Counts (ExtendsFrom c b k r (Quiet k r)) (tailCount a k r) :=
  counts_relabel ha hb (quiet_profile k r) (counts_block ha (a 0) r _) c

theorem hit_frame (h : Hit k d w) : Rainbow (shift d w) 0 k := by
  simpa [Hit] using (hit_shift k d 0 w).mpr (by simpa using h)

def itinerary (k r : Nat) : List Nat → Word α → Prop
  | [] => Quiet k r
  | d :: ds => fun w => First k d w ∧ itinerary k r ds (shift d w)

def gapProduct (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | d :: ds => f d * gapProduct f ds

/-- Prescribe every return and the final stretch, with arbitrary initial order. -/
theorem counts_itinerary (ha : Rainbow a 0 k) (hb : Rainbow b 0 k) (c : α)
    (ds : List Nat) (r : Nat) :
    Counts (ExtendsFrom c b k (ds.sum+r) (itinerary k r ds))
      (gapProduct (returnCount a k) ds * tailCount a k r) := by
  induction ds generalizing b with
  | nil => simpa [itinerary, gapProduct] using counts_quiet ha hb c r
  | cons d ds ih =>
    rw [List.sum_cons,Nat.add_assoc,gapProduct,Nat.mul_assoc,itinerary]
    exact counts_extend (first_profile k d).localOn (counts_first ha hb c d)
      (fun _ hu => ih (hit_frame hu.2.2.2.1))

/-- Zero and the running sums of the prescribed gaps. -/
def Marked : List Nat → Nat → Prop
  | [], j => j = 0
  | d :: ds, j => j = 0 ∨ (d ≤ j ∧ Marked ds (j-d))

theorem marked_zero (ds : List Nat) : Marked ds 0 := by
  cases ds <;> simp [Marked]

/-- Check that the recursive specification fixes every flag including zeros. -/
theorem itinerary_iff {ds : List Nat} (pos : ∀ d ∈ ds, 0 < d)
    (h0 : Hit k 0 w) (r : Nat) :
    itinerary k r ds w ↔ ∀ j, j ≤ ds.sum+r → (Hit k j w ↔ Marked ds j) := by
  induction ds generalizing w with
  | nil =>
    simp only [itinerary,Quiet,List.sum_nil,Nat.zero_add,Marked]
    constructor
    · intro h j hj
      exact ⟨fun hh => by by_cases z : j = 0; exact z; exact False.elim (h j (by omega) hj hh),
        fun hz => hz.symm ▸ h0⟩
    · intro h j hj hj' hit
      have := (h j hj').mp hit
      omega
  | cons d ds ih =>
    have hd := pos d (by simp)
    have ht : ∀ x ∈ ds, 0 < x := fun x hx => pos _ (by simp [hx])
    rw [itinerary,List.sum_cons]
    constructor
    · rintro ⟨⟨_,hs,bad⟩,rest⟩ j hj
      have tail := (ih ht ((hit_shift k d 0 w).mpr (by simpa using hs))).mp rest
      rw [Marked]
      by_cases z : j = 0
      · subst j
        simp [h0]
      by_cases h : d ≤ j
      · have eq := (hit_shift k d (j-d) w).symm.trans (tail (j-d) (by omega))
        simpa only [show d+(j-d)=j by omega, h,z, false_or,true_and] using eq
      · simp [z,h,bad j (by omega) (by omega)]
    · intro hp
      have hs : Hit k d w := (hp d (by omega)).mpr (by simp [Marked,marked_zero])
      refine ⟨⟨hd,hs,?_⟩,(ih ht ((hit_shift k d 0 w).mpr (by simpa using hs))).mpr ?_⟩
      · intro j hj hj' hit
        have m := (hp j (by omega)).mp hit
        rw [Marked] at m
        omega
      · intro j hj
        apply (hit_shift k d j w).trans
        have hm := hp (d+j) (by omega)
        simpa only [Marked, show d+j ≠ 0 by omega, show d ≤ d+j by omega,
          show d+j-d=j by omega, false_or,true_and] using hm

#print axioms ProfileOnly.localOn
#print axioms counts_relabel
#print axioms first_profile
#print axioms quiet_profile
#print axioms counts_all
#print axioms counts_first
#print axioms counts_quiet
#print axioms hit_frame
#print axioms counts_itinerary
#print axioms marked_zero
#print axioms itinerary_iff
end RainbowWindow
