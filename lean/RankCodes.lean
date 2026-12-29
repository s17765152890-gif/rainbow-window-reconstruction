import Recency

namespace RainbowWindow
variable {α : Type} {a w u v : Word α} {k j d n : Nat} {r t : Nat → Nat}

theorem deck_prefix (a : Word α) (k : Nat) (h : ∀ i, i < j → r i = t i) :
    deck a k r j = deck a k t j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [deck,deck,h j (by omega),ih (fun i hi => h i (by omega))]

/-- A finite prefix of letters uniquely specifies its prefix of ranks. -/
theorem ranks_injective (ha : Rainbow a 0 k) (hk : 0<k)
    (hr : Bounded k d r) (ht : Bounded k d t)
    (he : ∀ i, i < d+k → play a k r i = play a k t i) :
    ∀ i, i < d → r i = t i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have heq := he (i+k) (by omega)
    rw [play_new,play_new,← deck_prefix (r:=r) (t:=t) (j:=i) a k
      (fun p hp => ih p hp (by omega))] at heq
    have hdeck := (play_aligned (j:=i) (r:=r) ha hk (fun p hp => hr p (by omega))).2.1
    exact hdeck.2 _ _ (Nat.zero_le _) (hr _ hi) (Nat.zero_le _) (ht _ hi) heq

/-- Existence by appending the unique rank of the next letter.
Every finite code is canonically padded with zeros. -/
theorem ranks_exist (ha : Rainbow a 0 k) (hk : 0<k) (hf : Front a k w) (d : Nat) :
    ∃ r, Padded 0 d r ∧ Bounded k d r ∧ ∀ i, i < d+k → play a k r i = w i := by
  induction d with
  | zero =>
    refine ⟨fun _ => 0,fun _ _ => rfl,fun _ _ => hk,?_⟩
    intro i hi
    have il : i < k := by omega
    simpa [play,il] using (hf i il).symm
  | succ d ih =>
    obtain ⟨r,pad,hr,he⟩ := ih
    have hdeck := (play_aligned ha hk hr).2.1
    obtain ⟨x,_,hx,hx'⟩ := hdeck.1 (w (d+k))
    let t := fun i => if i=d then x else r i
    refine ⟨t,?_,?_,?_⟩
    · intro i hi
      simp [t,show i≠d by omega,pad _ (by omega : d≤i)]
    · intro i hi
      by_cases g : i=d
      · simpa [t,g] using hx
      · simpa [t,g] using hr i (by omega)
    · intro i hi
      have earlier : ∀ p, p < d → t p = r p := fun p hp => if_neg (by omega)
      by_cases old : i < d+k
      · apply Eq.trans _ (he i old)
        by_cases small : i < k
        · simp [play,small]
        · have h : i-k<d := by omega
          simp only [play,if_neg small, earlier _ h,
            deck_prefix (r:=t) (t:=r) (j:=i-k) a k (fun p hp => earlier p (by omega))]
      · rw [show i = d+k by omega,play_new,deck_prefix a k earlier,show t d=x by simp [t]]
        exact hx'

def Code (k d : Nat) (S : Nat → Prop) (r : Nat → Nat) : Prop :=
  Padded 0 d r ∧ Bounded k d r ∧ ∀ j, j ≤ d → (Clear r j ↔ S j)

def Flags (k d : Nat) (S : Nat → Prop) (w : Word α) : Prop :=
  ∀ j, j ≤ d → (Hit k j w ↔ S j)

theorem ranks_to_flags (ha : Rainbow a 0 k) (hk : 0 < k) (hr : Bounded k d r)
    (he : ∀ i, i < d+k → play a k r i = w i) (S : Nat → Prop) :
    (∀ j, j ≤ d → (Clear r j ↔ S j)) ↔ Flags k d S w := by
  have hit (j : Nat) (hj : j ≤ d) : Hit k j w ↔ Clear r j :=
    (hit_local hj _ w he).symm.trans (play_hit_iff ha hk (fun i hi => hr i (by omega)))
  exact ⟨fun h j hj => (hit j hj).trans (h _ hj),fun h j hj => (hit j hj).symm.trans (h _ hj)⟩

theorem counts_codes_iff (ha : Rainbow a 0 k) (hk : 0 < k) (c : α)
    (S : Nat → Prop) (d n : Nat) :
    Counts (Code k d S) n ↔ Counts (ExtendsFrom c a k d (Flags k d S)) n := by
  let decode := fun r => cut c (d+k) (play a k r)
  have ev (r : Nat → Nat) (i : Nat) (hi : i < d+k) : play a k r i = decode r i := by
    simp [decode,cut,hi]
  have into : ∀ r, Code k d S r → ExtendsFrom c a k d (Flags k d S) (decode r) := by
    intro r h
    refine ⟨cut_padded _ _ _,?_,(ranks_to_flags ha hk h.2.1 (ev r) S).mp h.2.2⟩
    intro i hi
    exact (ev r i (by omega)).symm.trans (by simp [play,hi])
  have inj : ∀ r t, Code k d S r → Code k d S t → decode r = decode t → r = t := by
    intro r t hr ht eq
    apply padded_ext hr.1 ht.1
    exact ranks_injective ha hk hr.2.1 ht.2.1 (fun i hi =>
      (ev r i hi).trans ((congrFun eq i).trans (ev t i hi).symm))
  have onto : ∀ w, ExtendsFrom c a k d (Flags k d S) w → ∃ r, Code k d S r ∧ decode r = w := by
    intro w hw
    obtain ⟨r,pad,hr,he⟩ := ranks_exist ha hk hw.2.1 d
    refine ⟨r,⟨pad,hr,(ranks_to_flags ha hk hr he S).mpr hw.2.2⟩,?_⟩
    exact padded_ext (cut_padded _ _ _) hw.1 (fun i hi => (ev r i hi).symm.trans (he i hi))
  constructor
  · exact fun h => h.transport decode into inj onto
  · intro h
    classical
    let encode := fun w => if h : ExtendsFrom c a k d (Flags k d S) w
      then Classical.choose (onto w h) else fun _ => 0
    have enc (w : Word α) (h : ExtendsFrom c a k d (Flags k d S) w) :
        Code k d S (encode w) ∧ decode (encode w) = w := by
      simpa only [encode,dif_pos h] using Classical.choose_spec (onto w h)
    apply h.transport encode (fun w hw => (enc w hw).1)
    · intro u v hu hv he
      exact (enc _ hu).2.symm.trans ((congrArg decode he).trans (enc _ hv).2)
    · intro r hr
      have h := into r hr
      exact ⟨_,h,inj _ _ (enc _ h).1 hr (enc _ h).2⟩

/-- Use one unit of coverage at every failed test and zero elsewhere. -/
theorem simple_code (hk : 2 ≤ k) {S : Nat → Prop} (h0 : S 0) (d : Nat) :
    ∃ r, Code k d S r := by
  classical
  let r := fun i => if i < d ∧ ¬ S (i+1) then 1 else 0
  refine ⟨r,fun i hi => by simp [r,show ¬ i<d by omega],?_,?_⟩
  · intro i hi
    dsimp [r]
    split <;> omega
  · intro j hj
    constructor
    · intro h
      by_cases z : j=0
      · exact z.symm ▸ h0
      apply Classical.byContradiction
      intro bad
      have test := h (j-1) (by omega)
      have he : r (j-1) = 1 := by
        simp [r,show j-1<d by omega,show j-1+1=j by omega,bad]
      omega
    · intro h i hi
      by_cases e : j=i+1
      · subst j
        simp [r,h]
      dsimp [r]
      split <;> omega

#print axioms deck_prefix
#print axioms ranks_injective
#print axioms ranks_exist
#print axioms ranks_to_flags
#print axioms counts_codes_iff
#print axioms simple_code
end RainbowWindow
