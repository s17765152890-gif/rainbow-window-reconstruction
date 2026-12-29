import ShortProfile

namespace RainbowWindow
variable {α : Type}

/-- An optional transposition of the first two tail colors. -/
def twist (b : Bool) (i : Nat) : Nat :=
  if b then (if i=0 then 1 else if i=1 then 0 else i) else i

theorem twist_twice (b : Bool) (i : Nat) : twist b (twist b i)=i := by
  cases b <;> simp [twist] <;> split <;> simp_all

theorem twist_lt (b : Bool) {i a : Nat} (ha : 2≤a) (hi : i<a) : twist b i<a := by
  cases b with
  | false => simpa [twist] using hi
  | true => by_cases hz : i=0 <;> by_cases ho : i=1 <;> simp [twist,hz,ho] <;> omega

/-- Start with 0,...,k-1, repeat a=min(k,d)-1 until index p=max(k,d),
then append the colors 0,...,a-1 in order, optionally swapping 0 and 1. -/
def gapIndex (k d : Nat) (b : Bool) (i : Nat) : Nat :=
  if i<k then i else if i≤max k d then min k d-1 else twist b (i-(max k d+1))

def gapWord (w : Nat → α) (k d : Nat) (b : Bool) : Nat → α :=
  fun i => w (gapIndex k d b i)

theorem gapWord_initial (w : Nat → α) {k d i : Nat} (b : Bool) (hi : i<k) :
    gapWord w k d b i = w i := by simp [gapWord,gapIndex,hi]

/-- A pointwise equality on a window preserves its rainbow status. -/
theorem rainbow_congr {w v : Nat → α} {lo hi : Nat}
    (h : ∀ i, lo≤i → i<hi → w i=v i) : Rainbow w lo hi ↔ Rainbow v lo hi := by
  constructor <;> rintro ⟨hc,hu⟩ <;> constructor
  · intro c; obtain ⟨i,il,ih,ie⟩ := hc c
    exact ⟨i,il,ih,(h i il ih).symm.trans ie⟩
  · intro i j il ih jl jh ie
    exact hu i j il ih jl jh ((h i il ih).trans (ie.trans (h j jl jh).symm))
  · intro c; obtain ⟨i,il,ih,ie⟩ := hc c
    exact ⟨i,il,ih,(h i il ih).trans ie⟩
  · intro i j il ih jl jh ie
    exact hu i j il ih jl jh ((h i il ih).symm.trans (ie.trans (h j jl jh)))

theorem gapWord_first {w : Nat → α} {k d : Nat} (b : Bool)
    (h : Rainbow w 0 k) : Rainbow (gapWord w k d b) 0 k :=
  (rainbow_congr (fun _ _ hi => gapWord_initial w b hi)).mpr h

/-- The terminal window's index map is a bijection onto the original colors. -/
theorem gapIndex_terminal_range {k d i : Nat} (hk : 3≤k) (hd : 3≤d)
    (b : Bool) (il : d≤i) (ih : i<d+k) : gapIndex k d b i<k := by
  unfold gapIndex
  split
  · assumption
  · rename_i hi
    split
    · omega
    · apply Nat.lt_of_lt_of_le (twist_lt b (a:=min k d-1) (by omega) (by omega))
      omega

theorem gapIndex_terminal_surj {k d c : Nat} (hk : 3≤k) (hd : 3≤d)
    (b : Bool) (hc : c<k) : ∃ i, d≤i ∧ i<d+k ∧ gapIndex k d b i=c := by
  by_cases hlow : c<min k d-1
  · let i := max k d+1+twist b c
    have htail := twist_lt b (a:=min k d-1) (by omega) hlow
    have hii : i-(max k d+1)=twist b c := by dsimp [i]; omega
    have hni : ¬ i<k := by dsimp [i]; omega
    have hnp : ¬ i≤max k d := by dsimp [i]; omega
    refine ⟨i, by dsimp [i]; omega, by dsimp [i]; omega, ?_⟩
    simp [gapIndex,hni,hnp,hii,twist_twice]
  · by_cases he : c=min k d-1
    · refine ⟨max k d, by omega, by omega, ?_⟩
      simp [gapIndex,show ¬max k d<k by omega,he]
    · have hdle : d≤c := by omega
      exact ⟨c,hdle,by omega,by simp [gapIndex,hc]⟩

theorem gapIndex_terminal_inj {k d i j : Nat} (hk : 3≤k) (hd : 3≤d)
    (b : Bool) (il : d≤i) (ih : i<d+k) (jl : d≤j) (jh : j<d+k)
    (h : gapIndex k d b i=gapIndex k d b j) : i=j := by
  have lowi : i<k → min k d-1<i := by omega
  have lowj : j<k → min k d-1<j := by omega
  have taili : max k d<i → twist b (i-(max k d+1))<min k d-1 := by
    intro H; exact twist_lt b (by omega) (by omega)
  have tailj : max k d<j → twist b (j-(max k d+1))<min k d-1 := by
    intro H; exact twist_lt b (by omega) (by omega)
  unfold gapIndex at h
  by_cases hi : i<k <;> by_cases hj : j<k <;> by_cases pi : i≤max k d <;> by_cases pj : j≤max k d <;> simp only [hi,hj,pi,pj,if_true,if_false] at h
  all_goals try omega
  all_goals try have := lowi hi
  all_goals try have := lowj hj
  all_goals try have := taili (by omega)
  all_goals try have := tailj (by omega)
  all_goals try omega
  all_goals have e := congrArg (twist b) h
  all_goals rw [twist_twice,twist_twice] at e
  all_goals omega

theorem gapWord_last {w : Nat → α} {k d : Nat} (hk : 3≤k) (hd : 3≤d)
    (b : Bool) (h : Rainbow w 0 k) : Rainbow (gapWord w k d b) d (d+k) := by
  constructor
  · intro c
    obtain ⟨j,_,jh,hj⟩ := h.1 c
    obtain ⟨i,il,ih,he⟩ := gapIndex_terminal_surj hk hd b jh
    exact ⟨i,il,ih,by simpa [gapWord,he] using hj⟩
  · intro i j il ih jl jh he
    apply gapIndex_terminal_inj hk hd b il ih jl jh
    exact h.2 (gapIndex k d b i) (gapIndex k d b j) (by omega)
      (gapIndex_terminal_range hk hd b il ih) (by omega) (gapIndex_terminal_range hk hd b jl jh) he

/-- Every intermediate window contains two identical colors. -/
theorem gapWord_middle_bad {w : Nat → α} {k d s : Nat} (hk : 3≤k) (hd : 3≤d)
    (b : Bool) (hs : 0<s) (ht : s<d) : ¬ Rainbow (gapWord w k d b) s (s+k) := by
  intro H
  by_cases hdk : d<k
  · have e : gapIndex k d b (d-1)=gapIndex k d b k := by
      simp [gapIndex,show d-1<k by omega,show ¬ k<k by omega,show k≤max k d by omega,show min k d=d by omega]
    have E := H.2 (d-1) k (by omega) (by omega) (by omega) (by omega) (congrArg w e)
    omega
  · let p := max s (k-1)
    have hrun (i : Nat) (hil : k-1≤i) (hih : i≤d) : gapIndex k d b i=k-1 := by
      unfold gapIndex
      by_cases hi : i<k
      · simp [hi]; omega
      · simp [hi,show i≤max k d by omega,show min k d=k by omega]
    have hp1 : gapIndex k d b p=k-1 := hrun p (by dsimp [p]; omega) (by dsimp [p]; omega)
    have hp2 : gapIndex k d b (p+1)=k-1 := hrun (p+1) (by dsimp [p]; omega) (by dsimp [p]; omega)
    have E := H.2 p (p+1) (by dsimp [p]; omega) (by dsimp [p]; omega)
      (by dsimp [p]; omega) (by dsimp [p]; omega) (congrArg w (hp1.trans hp2.symm))
    omega

/-- The two completions differ, while the original first window agrees. -/
theorem gapWord_differ {w : Nat → α} {k d : Nat} (hk : 3≤k)
    (h : Rainbow w 0 k) : gapWord w k d false (max k d+1) ≠ gapWord w k d true (max k d+1) := by
  have E : w 0 ≠ w 1 := by
    intro eq; have := h.2 0 1 (by omega) (by omega) (by omega) (by omega) eq; omega
  simpa [gapWord,gapIndex,twist,show ¬ max k d+1<k by omega,show ¬ max k d+1≤max k d by omega] using E

#print axioms twist_twice
#print axioms twist_lt
#print axioms gapWord_initial
#print axioms rainbow_congr
#print axioms gapWord_first
#print axioms gapIndex_terminal_range
#print axioms gapIndex_terminal_surj
#print axioms gapIndex_terminal_inj
#print axioms gapWord_last
#print axioms gapWord_middle_bad
#print axioms gapWord_differ
end RainbowWindow
