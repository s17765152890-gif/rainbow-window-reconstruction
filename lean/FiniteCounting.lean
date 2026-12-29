import RainbowWindow

/-!
A list with no repetitions witnesses the size of a specified set.
The proofs need no library for finite types or quotients.
-/
namespace RainbowWindow
variable {α β : Type} {P Q : α → Prop} {R : β → Prop} {m n : Nat}

/-- A duplicate-free list enumerates exactly the objects satisfying P. -/
def Counts (P : α → Prop) (n : Nat) : Prop :=
  ∃ xs : List α, xs.Nodup ∧ (∀ x, x ∈ xs ↔ P x) ∧ xs.length = n

theorem nodup_le_of_subset {xs ys : List α} (hx : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hx
    have hay : a ∈ ys := sub (by simp)
    have hsub : xs ⊆ ys.erase a := by
      intro b hb
      have ne : b ≠ a := by intro h; exact ha (h ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hb]))
    have h := ih ht hsub
    have positive : 0 < ys.length := List.length_pos_of_mem hay
    rw [List.length_erase_of_mem hay] at h
    simp only [List.length_cons]
    omega

theorem Counts.unique (h : Counts P m) (g : Counts P n) : m = n := by
  obtain ⟨xs,hx,ex,rfl⟩ := h
  obtain ⟨ys,hy,ey,rfl⟩ := g
  exact Nat.le_antisymm
    (nodup_le_of_subset hx (fun {x} hm => (ey x).mpr ((ex x).mp hm)))
    (nodup_le_of_subset hy (fun {x} hm => (ex x).mpr ((ey x).mp hm)))

/-- Used only with a separate finiteness witness. -/
noncomputable def sizeOfSet (P : α → Prop) : Nat := by
  classical
  exact if h : ∃ n, Counts P n then Classical.choose h else 0

theorem Counts.size (h : Counts P n) : sizeOfSet P = n := by
  classical
  have he : ∃ n, Counts P n := ⟨n,h⟩
  unfold sizeOfSet
  rw [dif_pos he]
  exact (Classical.choose_spec he).unique h

theorem Counts.congr (h : Counts P n) (e : ∀ a, P a ↔ Q a) : Counts Q n :=
  (show P = Q from funext (fun a => propext (e a))) ▸ h

theorem Counts.restrict (h : Counts P n) (sub : ∀ x, Q x → P x) :
    Counts Q (sizeOfSet Q) := by
  classical
  obtain ⟨xs,hd,he,_⟩ := h
  let ys := xs.filter (fun x => decide (Q x))
  have c : Counts Q ys.length := by
    refine ⟨ys, hd.sublist List.filter_sublist, ?_, rfl⟩
    intro x
    simp only [ys, List.mem_filter, he, decide_eq_true_eq]
    exact ⟨And.right,fun hx => ⟨sub x hx,hx⟩⟩
  rw [c.size]
  exact c

theorem Counts.pos_iff (h : Counts P n) : 0 < n ↔ ∃ x, P x := by
  obtain ⟨xs,_,he,rfl⟩ := h
  constructor
  · intro pos
    cases xs with
    | nil => simp at pos
    | cons x xs => exact ⟨x,(he x).mp (by simp)⟩
  · rintro ⟨x,hx⟩
    exact List.length_pos_of_mem ((he x).mpr hx)

theorem counts_zero (empty : ∀ x, ¬ P x) : Counts P 0 := by
  exact ⟨[], by simp, fun x => by simp [empty x], rfl⟩

theorem counts_single (a : α) (ha : P a) (uniq : ∀ x, P x → x = a) :
    Counts P 1 := by
  refine ⟨[a], by simp, ?_, rfl⟩
  intro x
  simp only [List.mem_singleton]
  exact ⟨fun h => h.symm ▸ ha, uniq x⟩

/-- Transfer finite counts by a bijection on the specified domains only. -/
theorem Counts.transport (h : Counts P n) (f : α → β)
    (into : ∀ x, P x → R (f x))
    (inj : ∀ x y, P x → P y → f x = f y → x = y)
    (onto : ∀ y, R y → ∃ x, P x ∧ f x = y) : Counts R n := by
  obtain ⟨xs,hd,he,rfl⟩ := h
  refine ⟨xs.map f, ?_, ?_, List.length_map f⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hd
    intro x y hx hy ne eq
    exact ne (inj x y ((he x).mp hx) ((he y).mp hy) eq)
  · intro y
    rw [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact into x ((he x).mp hx)
    · intro hy
      obtain ⟨x,hx,hxy⟩ := onto y hy
      exact ⟨x,(he x).mpr hx,hxy⟩

theorem Counts.union (h : Counts P m) (g : Counts Q n) (disj : ∀ x, P x → ¬ Q x) :
    Counts (fun x => P x ∨ Q x) (m+n) := by
  obtain ⟨xs,dx,ex,rfl⟩ := h
  obtain ⟨ys,dy,ey,rfl⟩ := g
  refine ⟨xs ++ ys, ?_, fun x => by simp [ex,ey], List.length_append⟩
  apply List.pairwise_append.mpr
  refine ⟨dx,dy,?_⟩
  intro x hx y hy he
  subst y
  exact disj x ((ex x).mp hx) ((ey x).mp hy)

/-- Sum the sizes of pairwise disjoint fibres over a list of labels. -/
theorem counts_sum (xs : List α) (hd : xs.Nodup) (B : α → β → Prop)
    (f : α → Nat) (hc : ∀ x, x ∈ xs → Counts (B x) (f x))
    (disj : ∀ x y, x ∈ xs → y ∈ xs → ∀ b, B x b → B y b → x = y) :
    Counts (fun b => ∃ x, x ∈ xs ∧ B x b) (xs.map f).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    exact counts_zero (by simp)
  | cons x xs ih =>
    obtain ⟨hx,hd'⟩ := List.nodup_cons.mp hd
    have ht := ih hd' (fun y hy => hc y (by simp [hy]))
      (fun y z hy hz => disj y z (by simp [hy]) (by simp [hz]))
    have h := (hc x (by simp)).union ht (by
      rintro b hb ⟨y,hy,hby⟩
      have eq := disj x y (by simp) (by simp [hy]) b hb hby
      exact hx (eq.symm ▸ hy))
    rw [List.map_cons, List.sum_cons]
    apply h.congr
    intro b
    constructor
    · rintro (hxb | ⟨y,hy,hby⟩)
      · exact ⟨x,by simp,hxb⟩
      · exact ⟨y,by simp [hy],hby⟩
    · rintro ⟨y,hy,hby⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inl hby
      · exact Or.inr ⟨y,hy',hby⟩

theorem sum_const_nat (xs : List α) (n : Nat) :
    (xs.map (fun _ => n)).sum = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- Group objects by a label with the same number of extensions at each label. -/
theorem Counts.fibres (h : Counts P m) (label : β → α)
    (into : ∀ y, R y → P (label y))
    (hf : ∀ x, P x → Counts (fun y => R y ∧ label y = x) n) :
    Counts R (m*n) := by
  obtain ⟨xs,hd,he,rfl⟩ := h
  have t := counts_sum xs hd (fun x y => R y ∧ label y = x) (fun _ => n)
    (fun x hx => hf x ((he x).mp hx))
    (fun _ _ _ _ _ h1 h2 => h1.2.symm.trans h2.2)
  rw [sum_const_nat] at t
  exact t.congr (fun y => ⟨fun ⟨_,_,hy,_⟩ => hy,
    fun hy => ⟨label y,(he _).mpr (into y hy),hy,rfl⟩⟩)

#print axioms nodup_le_of_subset
#print axioms Counts.unique
#print axioms Counts.size
#print axioms Counts.congr
#print axioms Counts.restrict
#print axioms Counts.pos_iff
#print axioms counts_zero
#print axioms counts_single
#print axioms Counts.transport
#print axioms Counts.union
#print axioms counts_sum
#print axioms sum_const_nat
#print axioms Counts.fibres
end RainbowWindow
