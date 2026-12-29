import CoverWindows

namespace RainbowWindow
variable {α : Type} {n p q k i : Nat} {u v : Word Nat} {a w : Word α}

/-- Restricted growth strings, with blocks numbered by first appearance.
Unused coordinates are zero. The parameter q is the number of blocks. -/
def Growth : Nat → Nat → Word Nat → Prop
  | 0, q, r => q=0 ∧ r=(fun _ => 0)
  | n+1, q, r => ∃ p u x, Growth n p u ∧ x ≤ p ∧
       q = (if x=p then p+1 else p) ∧ r = replaceAt u n x

theorem Growth.padded (h : Growth n q u) : Padded 0 n u := by
  induction n generalizing q u with
  | zero =>
    rw [Growth] at h
    exact fun i _ => congrFun h.2 i
  | succ n ih =>
    rw [Growth] at h
    obtain ⟨p,v,x,hv,_,_,rfl⟩ := h
    intro i hi
    simp [replaceAt,show i≠n by omega,ih hv i (by omega)]

theorem Growth.used (h : Growth n q u) (x : Nat) : Occurs u 0 n x ↔ x<q := by
  induction n generalizing q u with
  | zero =>
    rw [Growth] at h
    simp [Occurs,h.1]
  | succ n ih =>
    rw [Growth] at h
    obtain ⟨p,v,y,hv,le,rfl,rfl⟩ := h
    have e : Occurs (replaceAt v n y) 0 (n+1) x ↔ Occurs v 0 n x ∨ y=x := by
      constructor
      · rintro ⟨i,l,r,eq⟩
        by_cases h : i=n
        · exact Or.inr (by simpa [replaceAt,h] using eq)
        exact Or.inl ⟨i,l,by omega,by simpa [replaceAt,h] using eq⟩
      · rintro (⟨i,l,r,eq⟩ | eq)
        · exact ⟨i,l,by omega,by simp [replaceAt,show i≠n by omega,eq]⟩
        exact ⟨n,by omega,by omega,by simp [replaceAt,eq]⟩
    rw [e,ih hv]
    split <;> omega

theorem Growth.lt (h : Growth n q u) (hi : i<n) : u i < q :=
  (h.used _).mp ⟨i,by omega,hi,rfl⟩

/-- Two restricted growth strings for the same position partition agree
at every coordinate, including the fixed padding. -/
theorem Growth.canonical (h : Growth n p u) (g : Growth n q v)
    (same : diagram n u = diagram n v) : p=q ∧ u=v := by
  induction n generalizing p q u v with
  | zero => simp only [Growth] at h g; exact ⟨h.1.trans g.1.symm,h.2.trans g.2.symm⟩
  | succ n ih =>
    rw [Growth] at h g
    obtain ⟨p',r,x,hr,hx,rfl,rfl⟩ := h
    obtain ⟨q',s,y,hs,hy,rfl,rfl⟩ := g
    have agree (i j : Nat) (hi : i≤n) (hj : j≤n) :
        replaceAt r n x i = replaceAt r n x j ↔
        replaceAt s n y i = replaceAt s n y j := by
      simpa only [diagram,show i<n+1 by omega,show j<n+1 by omega,true_and] using
        (iff_of_eq (congrFun (congrFun same i) j))
    have sub : diagram n r = diagram n s := by
      funext i j
      apply propext
      unfold diagram
      by_cases hi : i<n
      · by_cases hj : j<n
        · simpa [hi,hj,replaceAt,show i≠n by omega,show j≠n by omega] using
            agree i j (by omega) (by omega)
        simp [hj]
      simp [hi]
    obtain ⟨rfl,rfl⟩ := ih hr hs sub
    have atLast (i : Nat) (hi : i<n) : r i=x ↔ r i=y := by
      simpa [replaceAt,show i≠n by omega] using agree i n (by omega) (by omega)
    have eq : x=y := by
      by_cases lt : x<p'
      · obtain ⟨i,_,hi,e⟩ := (hr.used _).mpr lt
        exact e.symm.trans ((atLast i hi).mp e)
      by_cases lt' : y<p'
      · obtain ⟨i,_,hi,e⟩ := (hr.used _).mpr lt'
        exact ((atLast i hi).mpr e).symm.trans e
      omega
    rw [eq]
    exact ⟨rfl,rfl⟩

theorem diagram_of_labels {f : Word α} (hf : Unique f 0 q) (h : Growth n q u)
    (label : ∀ i, i<n → w i=f (u i)) : diagram n u = diagram n w := by
  funext i j
  apply propext
  constructor
  · rintro ⟨l,r,e⟩
    exact ⟨l,r,by rw [label i l,label j r,e]⟩
  · rintro ⟨l,r,e⟩
    rw [label i l,label j r] at e
    exact ⟨l,r,hf _ _ (Nat.zero_le _) (h.lt l) (Nat.zero_le _) (h.lt r) e⟩

theorem growth_of_word (w : Word α) (n : Nat) :
    ∃ q u, ∃ f : Word α, Growth n q u ∧ Unique f 0 q ∧ ∀ i, i<n → w i=f (u i) := by
  induction n with
  | zero =>
    exact ⟨0,fun _ => 0,w,by simp [Growth],by intro i j _ hi; omega,by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨q,u,f,h,un,hf⟩ := ih
    by_cases old : Occurs f 0 q (w n)
    · obtain ⟨x,_,lt,eq⟩ := old
      refine ⟨q,replaceAt u n x,f,?_,un,?_⟩
      · rw [Growth]
        exact ⟨q,u,x,h,by omega,by simp [show x≠q by omega],rfl⟩
      intro i hi
      by_cases e : i=n
      · simp [replaceAt,e,eq]
      simp [replaceAt,e,hf i (by omega)]
    refine ⟨q+1,replaceAt u n q,replaceAt f q (w n),?_,?_,?_⟩
    · rw [Growth]
      exact ⟨q,u,q,h,by omega,by simp,rfl⟩
    · intro i j _ hi _ hj eq
      unfold replaceAt at eq
      split at eq <;> split at eq
      · omega
      · exact False.elim (old ⟨j,by omega,by omega,eq.symm⟩)
      · exact False.elim (old ⟨i,by omega,by omega,eq⟩)
      exact un _ _ (by omega) (by omega) (by omega) (by omega) eq
    intro i hi
    by_cases e : i=n
    · simp [replaceAt,e]
    have lt := h.lt (by omega : i<n)
    simp [replaceAt,e,show u i≠q by omega,hf i (by omega)]

theorem bounded_growth (ha : Rainbow a 0 k) (w : Word α) (n : Nat) :
    ∃ q u, q≤k ∧ Growth n q u ∧ diagram n u=diagram n w := by
  obtain ⟨q,u,f,h,un,hf⟩ := growth_of_word w n
  obtain ⟨ys,_,all,len⟩ := frame_counts ha
  have le := nodup_le_of_subset (letters_nodup un (Nat.le_refl q)) (ys:=ys)
    (fun {x} _ => (all x).mpr trivial)
  exact ⟨q,u,by simpa [letters,len] using le,h,diagram_of_labels un h hf⟩

#print axioms Growth.padded
#print axioms Growth.used
#print axioms Growth.lt
#print axioms Growth.canonical
#print axioms diagram_of_labels
#print axioms growth_of_word
#print axioms bounded_growth
end RainbowWindow
