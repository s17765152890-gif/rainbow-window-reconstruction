import RainbowWindow

namespace RainbowWindow
variable {α : Type}

/-- Shift coordinates; the interval is unchanged as a set of positions. -/
theorem rainbow_translate (w : Nat → α) (s k i : Nat) :
    Rainbow (fun j => w (s+j)) i (i+k) ↔ Rainbow w (s+i) (s+i+k) := by
  constructor
  · rintro ⟨hcov,huniq⟩
    constructor
    · intro c
      obtain ⟨j,hlo,hhi,hc⟩ := hcov c
      exact ⟨s+j,by omega,by omega,hc⟩
    · intro a b hal hah hbl hbh hab
      have h := huniq (a-s) (b-s) (by omega) (by omega) (by omega) (by omega)
        (by simpa only [show s+(a-s)=a by omega, show s+(b-s)=b by omega] using hab)
      omega
  · rintro ⟨hcov,huniq⟩
    constructor
    · intro c
      obtain ⟨j,hlo,hhi,hc⟩ := hcov c
      exact ⟨j-s,by omega,by omega, by simpa only [show s+(j-s)=j by omega] using hc⟩
    · intro a b hal hah hbl hbh hab
      have h := huniq (s+a) (s+b) (by omega) (by omega) (by omega) (by omega) hab
      omega

/-- Adjacent full windows append exactly the outgoing color. -/
theorem adjacent_color {w : Nat → α} {k : Nat} (hk : 1 ≤ k)
    (h0 : Rainbow w 0 k) (h1 : Rainbow w 1 (1+k)) : w k = w 0 := by
  have h := (rainbow_shift_iff (w:=w) (k:=k) (s:=1) (d:=1)
    (by omega) hk h0 h1.2).mp h1
  obtain ⟨i,_,hi,he⟩ := (h (w k)).mpr ⟨k, by omega, by omega, rfl⟩
  have hz : i=0 := by omega
  subst i
  exact he.symm

/-- The same rules at an arbitrary start. -/
theorem adjacent_at {w : Nat → α} {k s : Nat} (hk : 1 ≤ k)
    (h0 : Rainbow w s (s+k)) (h1 : Rainbow w (s+1) (s+1+k)) :
    w (s+k)=w s := by
  have A : Rainbow (fun j => w (s+j)) 0 k := by
    simpa using (rainbow_translate w s k 0).mpr (by simpa using h0)
  have B := (rainbow_translate w s k 1).mpr h1
  simpa using adjacent_color hk A B

theorem swap_at {w : Nat → α} {k s : Nat} (hk : 2 ≤ k)
    (h0 : Rainbow w s (s+k)) (h1 : ¬ Rainbow w (s+1) (s+1+k))
    (h2 : Rainbow w (s+2) (s+2+k)) :
    w (s+k)=w (s+1) ∧ w (s+k+1)=w s := by
  have A : Rainbow (fun j => w (s+j)) 0 k := by
    simpa using (rainbow_translate w s k 0).mpr (by simpa using h0)
  have B : ¬ Rainbow (fun j => w (s+j)) 1 (1+k) :=
    fun h => h1 ((rainbow_translate w s k 1).mp h)
  have C := (rainbow_translate w s k 2).mpr h2
  simpa only [Nat.add_assoc, Nat.add_zero] using isolated_defect_swap hk A B C

/-- Chain of consecutive rainbow starts beginning at zero, with gaps only 1 or 2.
The step of length two also records the non-rainbow intermediate window. -/
inductive ShortChain (w : Nat → α) (k : Nat) : Nat → Prop where
  | base : Rainbow w 0 k → ShortChain w k 0
  | one {s} : ShortChain w k s → Rainbow w (s+1) (s+1+k) → ShortChain w k (s+1)
  | two {s} : ShortChain w k s → ¬ Rainbow w (s+1) (s+1+k) →
      Rainbow w (s+2) (s+2+k) → ShortChain w k (s+2)

theorem ShortChain.last {w : Nat → α} {k s : Nat} (h : ShortChain w k s) :
    Rainbow w s (s+k) := by
  cases h with
  | base h => simpa using h
  | one _ h => exact h
  | two _ _ h => exact h

/-- For a short-gap profile, agreement on the initial rainbow window forces
agreement on every position through the last rainbow window. The words
need only have equal rainbow statuses through the terminal start. -/
theorem short_profile_unique {w v : Nat → α} {k s : Nat} (hk : 2 ≤ k)
    (h : ShortChain w k s)
    (hinit : ∀ i, i<k → w i=v i)
    (hprof : ∀ j, j≤s → (Rainbow w j (j+k) ↔ Rainbow v j (j+k))) :
    ∀ i, i<s+k → w i=v i := by
  induction h with
  | base h0 =>
    intro i hi
    exact hinit i (by omega)
  | @one s h0 h1 ih =>
    have hprev : ∀ i, i<s+k → w i=v i := ih (fun j hj => hprof j (by omega))
    have wstep := adjacent_at (w:=w) (k:=k) (s:=s) (by omega) h0.last h1
    have vstep := adjacent_at (w:=v) (k:=k) (s:=s) (by omega)
      ((hprof s (by omega)).mp h0.last) ((hprof (s+1) (by omega)).mp h1)
    intro i hi
    by_cases ho : i<s+k
    · exact hprev i ho
    · have ee : i=s+k := by omega
      subst i
      exact wstep.trans ((hprev s (by omega)).trans vstep.symm)
  | @two s h0 hbad h2 ih =>
    have hprev : ∀ i, i<s+k → w i=v i := ih (fun j hj => hprof j (by omega))
    have wstep := swap_at (w:=w) (k:=k) (s:=s) hk h0.last hbad h2
    have vb : ¬ Rainbow v (s+1) (s+1+k) :=
      fun h => hbad ((hprof (s+1) (by omega)).mpr h)
    have vstep := swap_at (w:=v) (k:=k) (s:=s) hk
      ((hprof s (by omega)).mp h0.last) vb ((hprof (s+2) (by omega)).mp h2)
    intro i hi
    by_cases ho : i<s+k
    · exact hprev i ho
    · by_cases he : i=s+k
      · subst i
        exact wstep.1.trans ((hprev (s+1) (by omega)).trans vstep.1.symm)
      · have ee : i=s+k+1 := by omega
        subst i
        exact wstep.2.trans ((hprev s (by omega)).trans vstep.2.symm)

/-- A directly checkable predecessor condition implies the inductive gap chain. -/
theorem short_chain_of_predecessors {w : Nat → α} {k s : Nat}
    (h0 : Rainbow w 0 k) (hs : Rainbow w s (s+k))
    (hpred : ∀ j, 0<j → j≤s → Rainbow w j (j+k) →
      Rainbow w (j-1) (j-1+k) ∨
      (2≤j ∧ Rainbow w (j-2) (j-2+k))) : ShortChain w k s := by
  have aux : ∀ j, j≤s → Rainbow w j (j+k) → ShortChain w k j := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj hr
      by_cases hzero : j=0
      · subst j
        exact .base h0
      · have hjpos : 0<j := by omega
        by_cases hprev : Rainbow w (j-1) (j-1+k)
        · have hch := ih (j-1) (by omega) (by omega) hprev
          have eq : j-1+1=j := by omega
          have next : Rainbow w (j-1+1) (j-1+1+k) := by simpa only [eq] using hr
          simpa only [eq] using ShortChain.one hch next
        · rcases hpred j hjpos hj hr with H | ⟨H2,Hr⟩
          · exact False.elim (hprev H)
          · have hch := ih (j-2) (by omega) (by omega) Hr
            have eq1 : j-2+1=j-1 := by omega
            have eq2 : j-2+2=j := by omega
            have bad : ¬ Rainbow w (j-2+1) (j-2+1+k) := by simpa only [eq1] using hprev
            have good : Rainbow w (j-2+2) (j-2+2+k) := by simpa only [eq2] using hr
            simpa only [eq2] using ShortChain.two hch bad good
  exact aux s (by omega) hs

/-- Conversely, the chain carries every rainbow start's short predecessor. -/
theorem ShortChain.predecessors {w : Nat → α} {k s : Nat} (h : ShortChain w k s) :
    ∀ j, 0<j → j≤s → Rainbow w j (j+k) →
      Rainbow w (j-1) (j-1+k) ∨
      (2≤j ∧ Rainbow w (j-2) (j-2+k)) := by
  induction h with
  | base _ => intro j hj hs _; omega
  | @one s hc _ ih =>
    intro j hp hj hr
    by_cases H : j≤s
    · exact ih j hp H hr
    · left
      have e : j-1=s := by omega
      simpa only [e] using hc.last
  | @two s hc hb _ ih =>
    intro j hp hj hr
    by_cases H : j≤s
    · exact ih j hp H hr
    · by_cases e : j=s+1
      · rw [e] at hr
        exact False.elim (hb hr)
      · right
        have es : j-2=s := by omega
        exact ⟨by omega, by simpa only [es] using hc.last⟩

/-- Exact equivalence with the ordinary mathematical gap condition. -/
theorem short_chain_iff_predecessors {w : Nat → α} {k s : Nat}
    (h0 : Rainbow w 0 k) (hs : Rainbow w s (s+k)) :
    ShortChain w k s ↔ (∀ j, 0<j → j≤s → Rainbow w j (j+k) →
      Rainbow w (j-1) (j-1+k) ∨ (2≤j ∧ Rainbow w (j-2) (j-2+k))) :=
  ⟨ShortChain.predecessors, short_chain_of_predecessors h0 hs⟩

variable {β : Type}

/-- Full-color status is invariant under a bijective color renaming. -/
theorem rainbow_relabel (f : α → β)
    (fi : ∀ a b, f a=f b → a=b) (fs : ∀ b, ∃ a, f a=b)
    (w : Nat → α) (lo hi : Nat) :
    Rainbow (fun i => f (w i)) lo hi ↔ Rainbow w lo hi := by
  constructor
  · rintro ⟨hc,hu⟩
    constructor
    · intro a
      obtain ⟨i,il,ih,ie⟩ := hc (f a)
      exact ⟨i,il,ih,fi (w i) a ie⟩
    · intro i j il ih jl jh he
      exact hu i j il ih jl jh (congrArg f he)
  · rintro ⟨hc,hu⟩
    constructor
    · intro b
      obtain ⟨a,ha⟩ := fs b
      obtain ⟨i,il,ih,ie⟩ := hc a
      exact ⟨i,il,ih,(congrArg f ie).trans ha⟩
    · intro i j il ih jl jh he
      exact hu i j il ih jl jh (fi (w i) (w j) he)

/-- A bijection respects the complete short-gap chain. -/
theorem ShortChain.relabel {w : Nat → α} {k s : Nat} (h : ShortChain w k s)
    (f : α → β) (fi : ∀ a b, f a=f b → a=b) (fs : ∀ b, ∃ a, f a=b) :
    ShortChain (fun i => f (w i)) k s := by
  induction h with
  | base h0 => exact .base ((rainbow_relabel f fi fs w 0 k).mpr h0)
  | one _ hg ih => exact .one ih ((rainbow_relabel f fi fs w _ _).mpr hg)
  | two _ hb hg ih =>
    exact .two ih (fun H => hb ((rainbow_relabel f fi fs w _ _).mp H))
      ((rainbow_relabel f fi fs w _ _).mpr hg)

/-- Short-gap profiles determine the entire word up to global bijective
color relabeling, without fixing the initial order or even the color type. -/
theorem short_profile_unique_up_to_renaming {w : Nat → α} {v : Nat → β} {k s : Nat}
    (hk : 2≤k) (h : ShortChain w k s) (hw0 : Rainbow w 0 k)
    (hp : ∀ j, j≤s → (Rainbow w j (j+k) ↔ Rainbow v j (j+k))) :
    ∃ f : α → β, (∀ a b, f a=f b → a=b) ∧ (∀ b, ∃ a, f a=b) ∧
      ∀ i, i<s+k → f (w i)=v i := by
  have hv0 : Rainbow v 0 k := by
    simpa using (hp 0 (by omega)).mp (by simpa using hw0)
  let first : α → Nat := fun a => Classical.choose (hw0.1 a)
  have first_spec (a : α) : first a < k ∧ w (first a)=a := by
    have H := Classical.choose_spec (hw0.1 a)
    exact ⟨H.2.1,H.2.2⟩
  let f : α → β := fun a => v (first a)
  have fi : ∀ a b, f a=f b → a=b := by
    intro a b H
    have e := hv0.2 (first a) (first b) (by omega) (first_spec a).1 (by omega) (first_spec b).1 H
    exact (first_spec a).2.symm.trans ((congrArg w e).trans (first_spec b).2)
  have fs : ∀ b, ∃ a, f a=b := by
    intro b
    obtain ⟨i,il,ih,ie⟩ := hv0.1 b
    have e := hw0.2 (first (w i)) i (by omega) (first_spec (w i)).1 il ih (first_spec (w i)).2
    exact ⟨w i, (congrArg v e).trans ie⟩
  have hinit : ∀ i, i<k → f (w i)=v i := by
    intro i hi
    have e := hw0.2 (first (w i)) i (by omega) (first_spec (w i)).1 (by omega) hi (first_spec (w i)).2
    exact congrArg v e
  have heprof : ∀ j, j≤s → (Rainbow (fun i => f (w i)) j (j+k) ↔ Rainbow v j (j+k)) := by
    intro j hj
    exact (rainbow_relabel f fi fs w j (j+k)).trans (hp j hj)
  exact ⟨f,fi,fs,short_profile_unique hk (h.relabel f fi fs) hinit heprof⟩

/-- Complete sufficient uniqueness theorem expressed without the inductive chain. -/
theorem short_gap_unique {w : Nat → α} {v : Nat → β} {k s : Nat}
    (hk : 2≤k) (hw0 : Rainbow w 0 k) (hws : Rainbow w s (s+k))
    (hpred : ∀ j, 0<j → j≤s → Rainbow w j (j+k) →
      Rainbow w (j-1) (j-1+k) ∨ (2≤j ∧ Rainbow w (j-2) (j-2+k)))
    (hp : ∀ j, j≤s → (Rainbow w j (j+k) ↔ Rainbow v j (j+k))) :
    ∃ f : α → β, (∀ a b, f a=f b → a=b) ∧ (∀ b, ∃ a, f a=b) ∧
      ∀ i, i<s+k → f (w i)=v i :=
  short_profile_unique_up_to_renaming hk (short_chain_of_predecessors hw0 hws hpred) hw0 hp

#print axioms rainbow_translate
#print axioms adjacent_color
#print axioms adjacent_at
#print axioms swap_at
#print axioms ShortChain.last
#print axioms short_profile_unique
#print axioms short_chain_of_predecessors
#print axioms ShortChain.predecessors
#print axioms short_chain_iff_predecessors
#print axioms rainbow_relabel
#print axioms ShortChain.relabel
#print axioms short_profile_unique_up_to_renaming
#print axioms short_gap_unique
end RainbowWindow
