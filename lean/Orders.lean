import FirstReturn

namespace RainbowWindow
variable {α : Type} {a w : Word α} {c : α} {k d n : Nat}

def fact : Nat → Nat
  | 0 => 1
  | m+1 => (m+1)*fact m

def letters (a : Word α) (d : Nat) := (List.range d).map a

theorem letters_mem (a : Word α) (d : Nat) (x : α) :
    x ∈ letters a d ↔ Occurs a 0 d x := by
  simp [letters,List.mem_map,Occurs]

theorem letters_nodup (ha : Unique a 0 k) (hd : d ≤ k) : (letters a d).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro i j hi hj ne he
  exact ne (ha _ _ (Nat.zero_le _) (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hd)
    (Nat.zero_le _) (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hd) he)

/-- A permutation of the specified list of distinct letters. -/
def Orders (xs : List α) (d : Nat) (w : Word α) : Prop :=
  Unique w 0 d ∧ ∀ x, Occurs w 0 d x ↔ x ∈ xs

theorem offset_occurs (w : Word α) (s d : Nat) (x : α) :
    Occurs (shift s w) 0 d x ↔ Occurs w s (s+d) x := by
  constructor
  · rintro ⟨i,_,hi,hx⟩
    exact ⟨s+i,by omega,by omega,hx⟩
  · rintro ⟨i,hl,hi,hx⟩
    exact ⟨i-s,by omega,by omega,by simpa [shift,show s+(i-s)=i by omega] using hx⟩

theorem offset_unique (w : Word α) (s d : Nat) :
    Unique (shift s w) 0 d ↔ Unique w s (s+d) := by
  constructor
  · intro h i j il ih jl jh he
    have eq := h (i-s) (j-s) (by omega) (by omega) (by omega) (by omega)
      (by simpa [shift,show s+(i-s)=i by omega,show s+(j-s)=j by omega] using he)
    omega
  · intro h i j il ih jl jh he
    have eq := h (s+i) (s+j) (by omega) (by omega) (by omega) (by omega) he
    omega

theorem orders_head [DecidableEq α] {xs : List α} (hx : xs.Nodup) :
    Orders xs (d+1) w ↔ w 0 ∈ xs ∧ Orders (xs.erase (w 0)) d (shift 1 w) := by
  constructor
  · rintro ⟨hu,hc⟩
    refine ⟨(hc _).mp ⟨0,by omega,by omega,rfl⟩, (offset_unique w 1 d).mpr ?_, ?_⟩
    · intro i j il ih jl jh he
      exact hu _ _ (by omega) (by omega) (by omega) (by omega) he
    · intro x
      rw [offset_occurs,hx.mem_erase_iff,← hc]
      constructor
      · rintro ⟨i,il,ih,hi⟩
        refine ⟨?_,⟨i,by omega,by omega,hi⟩⟩
        intro he
        have := hu i 0 (by omega) (by omega) (by omega) (by omega) (hi.trans he)
        omega
      · rintro ⟨ne,i,_,ih,hi⟩
        have : i ≠ 0 := by intro e; subst i; exact ne hi.symm
        exact ⟨i,by omega,by omega,hi⟩
  · rintro ⟨hh,hu,hc⟩
    have un := (offset_unique w 1 d).mp hu
    have tail (x : α) : Occurs w 1 (1+d) x ↔ x ≠ w 0 ∧ x ∈ xs :=
      (offset_occurs w 1 d x).symm.trans ((hc x).trans hx.mem_erase_iff)
    have neq (i : Nat) (il : 0<i) (ih : i<d+1) : w i ≠ w 0 :=
      ((tail _).mp ⟨i,il,by omega,rfl⟩).1
    constructor
    · intro i j il ih jl jh he
      by_cases h : i=0
      · subst i
        by_cases g : j=0
        · exact g.symm
        · exact False.elim (neq j (by omega) jh he.symm)
      by_cases g : j=0
      · subst j
        exact False.elim (neq i (by omega) ih he)
      exact un i j (by omega) (by omega) (by omega) (by omega) he
    · intro x
      constructor
      · rintro ⟨i,_,ih,hi⟩
        by_cases h : i=0
        · subst i
          exact hi ▸ hh
        exact ((tail x).mp ⟨i,by omega,by omega,hi⟩).2
      · intro h
        by_cases he : x = w 0
        · exact ⟨0,by omega,by omega,he.symm⟩
        obtain ⟨i,_,ih,hi⟩ := (tail x).mpr ⟨he,h⟩
        exact ⟨i,by omega,by omega,hi⟩

theorem counts_orders (c : α) (xs : List α) (hx : xs.Nodup) (hd : xs.length = d) :
    Counts (fun w => Padded c d w ∧ Orders xs d w) (fact d) := by
  classical
  induction d generalizing xs with
  | zero =>
    have hnil := List.eq_nil_of_length_eq_zero hd
    subst xs
    apply counts_single (fun _ => c)
    · refine ⟨fun _ _ => rfl,(by intro i j _ hi; omega),?_⟩
      simp [Occurs]
    · exact fun w hw => funext (fun i => hw.1 i (Nat.zero_le _))
  | succ d ih =>
    have hxs : Counts (fun x => x ∈ xs) (d+1) := ⟨xs,hx,fun _ => Iff.rfl,hd⟩
    rw [fact]
    apply hxs.fibres (fun w => w 0)
    · intro w hw
      exact ((orders_head hx).mp hw.2).1
    intro x hmem
    have hlen : (xs.erase x).length = d := by rw [List.length_erase_of_mem hmem,hd]; omega
    have ht := ih _ (hx.erase x) hlen
    let put := paste 1 (fun _ => x)
    have at_zero (v : Word α) : put v 0 = x := by simp [put,paste]
    apply ht.transport put
    · intro v hv
      refine ⟨⟨?_,(orders_head hx).mpr ?_⟩,at_zero v⟩
      · intro i hi
        simpa [put,paste,show ¬ i < 1 by omega] using hv.1 (i-1) (by omega)
      · rw [at_zero]
        exact ⟨hmem, by simpa only [put,shift_paste] using hv.2⟩
    · intro v u _ _ h
      simpa only [put,shift_paste] using congrArg (shift 1) h
    · rintro w ⟨⟨pad,o⟩,eq⟩
      have h := ((orders_head hx).mp o).2
      rw [eq] at h
      refine ⟨shift 1 w, ⟨fun i hi => pad (1+i) (by omega),h⟩,?_⟩
      funext i
      by_cases hi : i<1
      · simpa only [show i=0 by omega,at_zero] using eq.symm
      · simp [put,paste,hi,shift,show 1+(i-1)=i by omega]

theorem counts_suffix {P : Word α → Prop} (a : Word α) (k : Nat)
    (t : Counts (fun w => Padded c d w ∧ P w) n) :
    Counts (ExtendsFrom c a k d (fun w => P (shift k w))) n := by
  apply t.transport (paste k a)
  · intro v hv
    refine ⟨?_, fun i hi => by simp [paste,hi],by simpa only [shift_paste] using hv.2⟩
    intro i hi
    simpa [paste,show ¬ i<k by omega] using hv.1 (i-k) (by omega)
  · intro u v _ _ he
    simpa only [shift_paste] using congrArg (shift k) he
  · rintro w ⟨pad,fr,h⟩
    refine ⟨shift k w,⟨fun i hi => pad (k+i) (by omega),h⟩,?_⟩
    funext i
    by_cases hi : i<k
    · simp [paste,hi,fr i hi]
    · simp [paste,hi,shift,show k+(i-k)=i by omega]

#print axioms letters_mem
#print axioms letters_nodup
#print axioms offset_occurs
#print axioms offset_unique
#print axioms orders_head
#print axioms counts_orders
#print axioms counts_suffix
end RainbowWindow
