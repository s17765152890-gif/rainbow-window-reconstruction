import GapSplice

namespace RainbowWindow
variable {α : Type}

/-- The entire rainbow-status profile through start s uniquely determines
its word up to one global color bijection (on indices below s+k). -/
def ProfileRigid (w : Nat → α) (k s : Nat) : Prop :=
  ∀ v : Nat → α, (∀ j, j≤s → (Rainbow w j (j+k) ↔ Rainbow v j (j+k))) →
    ∃ f : α → α, (∀ a b, f a=f b → a=b) ∧ (∀ b, ∃ a, f a=b) ∧
      ∀ i, i<s+k → f (w i)=v i

/-- A finite prefix of possible starts always has a last rainbow start
when its start zero is rainbow. -/
theorem last_rainbow_le {w : Nat → α} {k : Nat} (h0 : Rainbow w 0 k) (m : Nat) :
    ∃ l, l≤m ∧ Rainbow w l (l+k) ∧ (∀ j, l<j → j≤m → ¬ Rainbow w j (j+k)) := by
  induction m with
  | zero => exact ⟨0,by omega,by simpa using h0,fun j hj hjm => by omega⟩
  | succ m ih =>
    by_cases H : Rainbow w (m+1) (m+1+k)
    · exact ⟨m+1,by omega,H,fun j hj hjm => by omega⟩
    · obtain ⟨l,hl,hr,hb⟩ := ih
      refine ⟨l,by omega,hr,?_⟩
      intro j hj hjm
      by_cases Hle : j≤m
      · exact hb j hj Hle
      · have E : j=m+1 := by omega
        simpa only [E] using H

/-- If a word has an offending positive rainbow start without either short
predecessor, there are two inequivalent realizations of its whole profile. -/
theorem no_short_predecessor_not_rigid {w : Nat → α} {k s j : Nat}
    (hk : 3≤k) (h0 : Rainbow w 0 k) (hj : 0<j) (hjs : j≤s)
    (hr : Rainbow w j (j+k)) (h1 : ¬ Rainbow w (j-1) (j-1+k))
    (h2 : ¬ (2≤j ∧ Rainbow w (j-2) (j-2+k))) : ¬ ProfileRigid w k s := by
  intro rig
  obtain ⟨l,hle,hl,hbad⟩ := last_rainbow_le h0 (j-1)
  let d := j-l
  have H1 : l≠j-1 := by intro E; exact h1 (E ▸ hl)
  have H2 : l≠j-2 := by
    intro E
    have J : 2≤j := by omega
    exact h2 ⟨J,E ▸ hl⟩
  have hd : 3≤d := by dsimp [d]; omega
  have e : l+d=j := by dsimp [d]; omega
  have hr' : Rainbow w (l+d) (l+d+k) := by simpa only [e] using hr
  obtain ⟨u,v,hu,hv,_,hn⟩ := long_gap_two_words hk hd hl hr' (by omega : l+d≤s)
    (fun n hnl hnr => hbad n hnl (by omega))
  obtain ⟨f,fi,fs,hu'⟩ := rig u (fun n _ => (hu n).symm)
  obtain ⟨g,_,_,hv'⟩ := rig v (fun n _ => (hv n).symm)
  let inv : α → α := fun a => Classical.choose (fs a)
  have inv_f (a : α) : inv (f a)=a := fi _ _ (Classical.choose_spec (fs (f a)))
  apply hn
  refine ⟨fun a => g (inv a),?_⟩
  intro i hi
  change g (inv (u i)) = v i
  rw [←hu' i hi,inv_f,hv' i hi]

/-- Complete uniqueness criterion for k ≥ 3, assuming both endpoint
windows are rainbow. All other starts need only have the same binary profile. -/
theorem profile_rigid_iff_short_gaps {w : Nat → α} {k s : Nat}
    (hk : 3≤k) (h0 : Rainbow w 0 k) (hs : Rainbow w s (s+k)) :
    ProfileRigid w k s ↔ (∀ j, 0<j → j≤s → Rainbow w j (j+k) →
      Rainbow w (j-1) (j-1+k) ∨ (2≤j ∧ Rainbow w (j-2) (j-2+k))) := by
  constructor
  · intro H j hj hjs hr
    by_cases h1 : Rainbow w (j-1) (j-1+k)
    · exact Or.inl h1
    · by_cases h2 : 2≤j ∧ Rainbow w (j-2) (j-2+k)
      · exact Or.inr h2
      · exact False.elim (no_short_predecessor_not_rigid hk h0 hj hjs hr h1 h2 H)
  · intro H v hv
    exact short_gap_unique (by omega) h0 hs H hv

#print axioms last_rainbow_le
#print axioms no_short_predecessor_not_rigid
#print axioms profile_rigid_iff_short_gaps
end RainbowWindow
