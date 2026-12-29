import LongGap

namespace RainbowWindow
variable {α : Type}

/-- Two rainbow windows at the same coordinates canonically identify colors. -/
theorem window_bijection {w v : Nat → α} {lo hi : Nat}
    (hw : Rainbow w lo hi) (hv : Rainbow v lo hi) :
    ∃ f : α → α, (∀ a b, f a=f b → a=b) ∧ (∀ b, ∃ a, f a=b) ∧
      ∀ i, lo≤i → i<hi → f (w i)=v i := by
  let pick : α → Nat := fun a => Classical.choose (hw.1 a)
  have spec (a : α) : lo≤pick a ∧ pick a<hi ∧ w (pick a)=a := Classical.choose_spec (hw.1 a)
  let f : α → α := fun a => v (pick a)
  have fi : ∀ a b, f a=f b → a=b := by
    intro a b he
    have E := hv.2 (pick a) (pick b) (spec a).1 (spec a).2.1 (spec b).1 (spec b).2.1 he
    exact (spec a).2.2.symm.trans ((congrArg w E).trans (spec b).2.2)
  have matchi : ∀ i, lo≤i → i<hi → f (w i)=v i := by
    intro i il ih
    have E := hw.2 (pick (w i)) i (spec (w i)).1 (spec (w i)).2.1 il ih (spec (w i)).2.2
    exact congrArg v E
  have fs : ∀ b, ∃ a, f a=b := by
    intro b
    obtain ⟨i,il,ih,he⟩ := hv.1 b
    exact ⟨w i,(matchi i il ih).trans he⟩
  exact ⟨f,fi,fs,matchi⟩

/-- Preserve the original prefix, insert a local first-return block, and
relabel the remaining suffix to match the new right-hand rainbow window. -/
def splice (w q : Nat → α) (f : α → α) (k l r : Nat) : Nat → α :=
  fun i => if i<l+k then w i else if i<r+k then q i else f (w i)

/-- The splice agrees with the original prefix, the replacement block, and
its relabeled suffix on the three required ranges, including overlaps. -/
theorem splice_prefix (w q : Nat → α) (f : α → α) {k l r i : Nat} (hi : i<l+k) :
    splice w q f k l r i = w i := by simp [splice,hi]

theorem splice_block {w q : Nat → α} {k l r i : Nat} (f : α → α)
    (hleft : ∀ j, l≤j → j<l+k → q j=w j)
    (il : l≤i) (ih : i<r+k) : splice w q f k l r i=q i := by
  unfold splice
  by_cases H : i<l+k
  · simpa [H] using (hleft i il H).symm
  · simp [H,ih]

theorem splice_suffix {w q : Nat → α} {k l r i : Nat} {f : α → α}
    (hl : l≤r) (hleft : ∀ j, l≤j → j<l+k → q j=w j)
    (hright : ∀ j, r≤j → j<r+k → f (w j)=q j)
    (il : r≤i) : splice w q f k l r i=f (w i) := by
  by_cases H : i<r+k
  · exact (splice_block f hleft (by omega) H).trans (hright i il H).symm
  · simp [splice,show ¬i<l+k by omega,H]

/-- One optional-tail choice can be inserted at any long gap while preserving
ALL rainbow statuses, not only those of the replacement interval. -/
theorem replace_gap {w : Nat → α} {k l d : Nat} (hk : 3≤k) (hd : 3≤d)
    (hl : Rainbow w l (l+k)) (hr : Rainbow w (l+d) (l+d+k))
    (hbad : ∀ j, l<j → j<l+d → ¬ Rainbow w j (j+k)) (b : Bool) :
    ∃ v : Nat → α, (∀ i, i<l+k → v i=w i) ∧
      (∀ i, l≤i → i<l+d+k → v i=gapWord (fun z => w (l+z)) k d b (i-l)) ∧
      (∀ j, Rainbow v j (j+k) ↔ Rainbow w j (j+k)) := by
  let localWord := gapWord (fun z => w (l+z)) k d b
  let q : Nat → α := fun i => localWord (i-l)
  have h0 : Rainbow (fun z => w (l+z)) 0 k := by
    simpa using (rainbow_translate w l k 0).mpr (by simpa using hl)
  have q_local (j : Nat) : (fun i => q (l+i)) = localWord := by
    funext i
    dsimp [q]; congr 1; omega
  have q_last : Rainbow q (l+d) (l+d+k) := by
    apply (rainbow_translate q l k d).mp
    rw [q_local d]
    exact gapWord_last hk hd b h0
  have q_bad (j : Nat) (jl : l<j) (jh : j<l+d) : ¬ Rainbow q j (j+k) := by
    intro H
    have he : l+(j-l)=j := by omega
    have T : Rainbow q (l+(j-l)) (l+(j-l)+k) := by simpa only [he] using H
    have U := (rainbow_translate q l k (j-l)).mpr T
    rw [q_local (j-l)] at U
    exact gapWord_middle_bad hk hd b (s:=j-l) (by omega) (by omega) U
  have q_left : ∀ i, l≤i → i<l+k → q i=w i := by
    intro i il ih
    dsimp [q,localWord]
    rw [gapWord_initial _ b (by omega : i-l<k)]
    congr 1; omega
  obtain ⟨f,fi,fs,fmatch⟩ := window_bijection hr q_last
  let v := splice w q f k l (l+d)
  refine ⟨v,fun i hi => splice_prefix w q f hi, ?_, ?_⟩
  · intro i il ih
    exact splice_block f q_left il ih
  · intro j
    by_cases hj : j≤l
    · exact rainbow_congr (fun i _ ih => splice_prefix w q f (by omega : i<l+k))
    · by_cases hmid : j<l+d
      · have H := rainbow_congr (w:=v) (v:=q) (lo:=j) (hi:=j+k)
          (fun i il ih => splice_block f q_left (by omega) (by omega))
        constructor
        · intro he; exact False.elim (q_bad j (by omega) hmid (H.mp he))
        · intro he; exact False.elim (hbad j (by omega) hmid he)
      · have H := rainbow_congr (w:=v) (v:=fun i => f (w i)) (lo:=j) (hi:=j+k)
          (fun i il _ => splice_suffix (by omega : l≤l+d) q_left fmatch (by omega))
        exact H.trans (rainbow_relabel f fi fs w j (j+k))

/-- A long gap forces two realizations agreeing on the entire prefix through
the left hit. The left hit fixes every letter, even when the first test fails.
No map of letters identifies the two words on the observed interval. -/
theorem long_gap_two_words {w : Nat → α} {k l d s : Nat} (hk : 3≤k) (hd : 3≤d)
    (hl : Rainbow w l (l+k)) (hr : Rainbow w (l+d) (l+d+k))
    (hs : l+d≤s) (hbad : ∀ j, l<j → j<l+d → ¬ Rainbow w j (j+k)) :
    ∃ u v : Nat → α, (∀ j, Rainbow u j (j+k) ↔ Rainbow w j (j+k)) ∧
      (∀ j, Rainbow v j (j+k) ↔ Rainbow w j (j+k)) ∧
      (∀ i, i<l+k → u i=w i ∧ v i=w i) ∧
      ¬ (∃ f : α → α, ∀ i, i<s+k → f (u i)=v i) := by
  obtain ⟨u,up,ub,ur⟩ := replace_gap hk hd hl hr hbad false
  obtain ⟨v,vp,vb,vr⟩ := replace_gap hk hd hl hr hbad true
  refine ⟨u,v,ur,vr,fun i hi => ⟨up i hi,vp i hi⟩,?_⟩
  rintro ⟨f,hf⟩
  have fix (a : α) : f a=a := by
    obtain ⟨i,_,ih,ie⟩ := hl.1 a
    have T := hf i (by omega)
    rw [up i (by omega), vp i (by omega), ie] at T
    exact T
  let i := l+max k d+1
  have ib : i<l+d+k := by dsimp [i]; omega
  have E := hf i (by omega)
  rw [fix,ub i (by dsimp [i]; omega) ib,vb i (by dsimp [i]; omega) ib] at E
  have Eidx : i-l=max k d+1 := by dsimp [i]; omega
  rw [Eidx] at E
  have hfirst : Rainbow (fun z => w (l+z)) 0 k := by
    simpa using (rainbow_translate w l k 0).mpr (by simpa using hl)
  exact gapWord_differ hk hfirst E

#print axioms window_bijection
#print axioms splice_prefix
#print axioms splice_block
#print axioms splice_suffix
#print axioms replace_gap
#print axioms long_gap_two_words
end RainbowWindow
