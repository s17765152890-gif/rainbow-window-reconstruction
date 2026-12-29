import ProfileSides

namespace RainbowWindow
variable {α β : Type} {P : α → Prop} {Q : β → Prop} {m n d k j : Nat}
  {S T : Nat → Prop} {r t : Nat → Nat}

/-- Compare counts via an injection, retaining the equality case. -/
theorem Counts.embedding (p : Counts P m) (q : Counts Q n) (f : α → β)
    (into : ∀ x, P x → Q (f x)) (inj : ∀ x y, P x → P y → f x = f y → x = y) :
    m ≤ n ∧ (m = n ↔ ∀ y, Q y → ∃ x, P x ∧ f x = y) := by
  let R (y : β) := ∃ x, P x ∧ f x = y
  have im : Counts R m := p.transport f (fun x hx => ⟨x,hx,rfl⟩) inj (fun _ h => h)
  have rest := q.restrict (Q := fun y => Q y ∧ ¬ R y) (fun _ h => h.1)
  have u := im.union rest (fun _ h g => g.2 h)
  have eq := q.unique (u.congr (by
    intro y
    constructor
    · rintro (⟨x,hx,rfl⟩ | ⟨h,_⟩)
      · exact into x hx
      · exact h
    · intro hy
      exact (Classical.em (R y)).elim Or.inl (fun hn => Or.inr ⟨hy,hn⟩)))
  refine ⟨by omega,?_⟩
  constructor
  · intro he y hy
    apply Classical.byContradiction
    intro g
    have hpos := rest.pos_iff.mpr ⟨y,hy,g⟩
    omega
  · intro h
    have z := rest.unique (counts_zero (fun y g => g.2 (h y g.1)))
    omega

/-- Natural alphabet, available without hypotheses on a supplied word. -/
def standard (k : Nat) (hk : 0 < k) : Word (Fin k) :=
  fun i => if h : i<k then ⟨i,h⟩ else ⟨0,hk⟩

theorem standard_frame (hk : 0 < k) : Rainbow (standard k hk) 0 k := by
  constructor
  · intro x
    exact ⟨x.val,by omega,x.isLt,by simp [standard,x.isLt]⟩
  · intro i j _ hi _ hj he
    simpa [standard,hi,hj] using congrArg Fin.val he

/-- A box of permissible codes forbids all crossings of specified hits. -/
def Permitted (k d : Nat) (S : Nat → Prop) (r : Nat → Nat) : Prop :=
  Padded 0 d r ∧ Bounded k d r ∧ ∀ j, j ≤ d → S j → Clear r j

theorem Code.permitted (h : Code k d S r) : Permitted k d S r :=
  ⟨h.1,h.2.1,fun _ hj => (h.2.2 _ hj).mpr⟩

/-- The fibre is an upper set in the permissible box. -/
theorem Code.raise (h : Code k d S r) (p : Permitted k d S t) (le : ∀ i, r i ≤ t i) :
    Code k d S t := by
  refine ⟨p.1,p.2.1,?_⟩
  intro j hj
  refine ⟨?_,p.2.2 _ hj⟩
  intro clear
  apply (h.2.2 j hj).mp
  intro i hi
  have := clear i hi
  have := le i
  omega

theorem Code.join (h : Code k d S r) (g : Code k d S t) :
    Code k d S (fun i => max (r i) (t i)) := by
  apply h.raise _ (fun i => Nat.le_max_left _ _)
  refine ⟨fun i hi => by simp [h.1 i hi,g.1 i hi],?_,?_⟩
  · intro i hi
    have := h.2.1 i hi
    have := g.2.1 i hi
    change max (r i) (t i) < k
    omega
  · intro j hj hs i hi
    have := (h.2.2 j hj).mpr hs i hi
    have := (g.2.2 j hj).mpr hs i hi
    change i + max (r i) (t i) < j
    omega

theorem Code.at_hit (h : Code k d S r) (hj : j+1 ≤ d) (hs : S (j+1)) : r j = 0 := by
  have := (h.2.2 _ hj).mpr hs j (by omega)
  omega

def Includes (d : Nat) (S T : Nat → Prop) := ∀ j, j ≤ d → S j → T j

/-- Symbols removed from T in order to obtain S all lie between two
immediately adjacent surviving hits. -/
def Isolated (d : Nat) (S T : Nat → Prop) :=
  ∀ j, j ≤ d → T j → ¬ S j → 0 < j ∧ S (j-1) ∧ j < d ∧ S (j+1)

noncomputable def fill (d : Nat) (S T : Nat → Prop) (r : Nat → Nat) (i : Nat) : Nat := by
  classical
  exact if i < d ∧ T (i+1) ∧ ¬ S (i+1) then 1 else r i

theorem fill_code (hk : 2 ≤ k) (hs : S 0) (sub : Includes d S T) (h : Code k d T r) :
    Code k d S (fill d S T r) := by
  refine ⟨fun i hi => by simp [fill, show ¬ i < d by omega,h.1 i hi],?_,?_⟩
  · intro i hi
    have := h.2.1 i hi
    unfold fill
    split <;> omega
  · intro j hj
    constructor
    · intro clear
      have asBefore : Clear r j := by
        intro i hi
        have he := clear i hi
        unfold fill at he
        split at he
        · rename_i g
          have := h.at_hit (by omega : i+1≤d) g.2.1
          omega
        · exact he
      have marked := (h.2.2 j hj).mp asBefore
      by_cases hz : j=0
      · exact hz.symm ▸ hs
      apply Classical.byContradiction
      intro bad
      have test := clear (j-1) (by omega)
      have one : fill d S T r (j-1) = 1 := by
        simp [fill,show j-1<d by omega, show j-1+1=j by omega,marked,bad]
      omega
    · intro hit i hi
      have hc := (h.2.2 j hj).mpr (sub j hj hit) i hi
      unfold fill
      split
      · rename_i g
        have : i+1 ≠ j := by intro e; exact g.2.2 (e.symm ▸ hit)
        omega
      · exact hc

theorem fill_inj (h : Code k d T r) (g : Code k d T t) (he : fill d S T r = fill d S T t) :
    r = t := by
  funext i
  have e := congrFun he i
  unfold fill at e
  split at e
  · rename_i hi
    rw [h.at_hit (by omega) hi.2.1, g.at_hit (by omega) hi.2.1]
  · exact e

#print axioms Counts.embedding
#print axioms standard_frame
#print axioms Code.permitted
#print axioms Code.raise
#print axioms Code.join
#print axioms Code.at_hit
#print axioms fill_code
#print axioms fill_inj
end RainbowWindow
