import GrowthStrings

namespace RainbowWindow
variable {n q p c : Nat} {u : Word Nat} {P : Nat → Prop}

/-- Stirling numbers of the second kind, including the empty partition. -/
def stirling : Nat → Nat → Nat
  | 0, q => if q=0 then 1 else 0
  | _+1, 0 => 0
  | n+1, q+1 => stirling n (q+1) * (q+1) + stirling n q

def AppendGrowth (n q : Nat) (P : Nat → Prop) (v : Word Nat) :=
  ∃ u x, Growth n q u ∧ P x ∧ v=replaceAt u n x

theorem Growth.undo (h : Growth n q u) (x : Nat) :
    cut 0 n (replaceAt u n x) = u := by
  funext i
  by_cases lt : i<n
  · simp [cut,replaceAt,lt,show i≠n by omega]
  simp [cut,lt,h.padded i (by omega)]

theorem counts_append_growth (h : Counts (Growth n q) p) (t : Counts P c) :
    Counts (AppendGrowth n q P) (p*c) := by
  apply h.fibres (cut 0 n)
  · rintro _ ⟨u,x,hu,_,rfl⟩
    rw [hu.undo]
    exact hu
  intro u hu
  apply t.transport (replaceAt u n)
  · intro x hx
    exact ⟨⟨u,x,hu,hx,rfl⟩,hu.undo x⟩
  · intro x y _ _ e
    simpa [replaceAt] using congrFun e n
  · rintro _ ⟨⟨v,x,hv,hx,rfl⟩,eq⟩
    rw [hv.undo] at eq
    exact ⟨x,hx,by rw [eq]⟩

theorem growth_split (n q : Nat) (u : Word Nat) :
    Growth (n+1) (q+1) u ↔
      AppendGrowth n (q+1) (fun x => x<q+1) u ∨
      AppendGrowth n q (fun x => x=q) u := by
  rw [Growth]
  constructor
  · rintro ⟨p,v,x,h,le,e,rfl⟩
    split at e
    · have eq : p=q := by omega
      rw [eq] at h
      exact Or.inr ⟨v,x,h,by omega,rfl⟩
    · subst p
      exact Or.inl ⟨v,x,h,by omega,rfl⟩
  · rintro (⟨v,x,h,lt,rfl⟩|⟨v,x,h,eq,rfl⟩)
    · exact ⟨q+1,v,x,h,by omega,by simp [show x≠q+1 by omega],rfl⟩
    exact ⟨q,v,x,h,by omega,by simp [eq],rfl⟩

theorem growth_disjoint (n q : Nat) (u : Word Nat)
    (l : AppendGrowth n (q+1) (fun x => x<q+1) u)
    (r : AppendGrowth n q (fun x => x=q) u) : False := by
  obtain ⟨v,x,hv,_,rfl⟩ := l
  obtain ⟨w,y,hw,_,eq⟩ := r
  have same := congrArg (cut 0 n) eq
  rw [hv.undo,hw.undo] at same
  subst w
  have bad := (hv.canonical hw rfl).1
  omega

theorem counts_growth (n q : Nat) : Counts (Growth n q) (stirling n q) := by
  induction n generalizing q with
  | zero =>
    by_cases eq : q=0
    · rw [stirling,if_pos eq]
      apply counts_single (fun _ => 0)
      · exact ⟨eq,rfl⟩
      · intro v h
        rw [Growth] at h
        exact h.2
    rw [stirling,if_neg eq]
    exact counts_zero (fun _ h => eq (by rw [Growth] at h; exact h.1))
  | succ n ih =>
    cases q with
    | zero =>
      rw [stirling]
      apply counts_zero
      intro v hv
      rw [Growth] at hv
      obtain ⟨q,u,x,_,le,e,_⟩ := hv
      split at e <;> omega
    | succ q =>
      rw [stirling]
      have range : Counts (fun x => x<q+1) (q+1) :=
        ⟨List.range (q+1),List.nodup_range,fun _ => List.mem_range,List.length_range⟩
      have one : Counts (fun x => x=q) 1 := counts_single q rfl (fun _ eq => eq)
      have fresh := counts_append_growth (ih q) one
      rw [Nat.mul_one] at fresh
      have both := (counts_append_growth (ih (q+1)) range).union fresh (growth_disjoint n q)
      exact both.congr (fun u => (growth_split n q u).symm)

#print axioms Growth.undo
#print axioms counts_append_growth
#print axioms growth_split
#print axioms growth_disjoint
#print axioms counts_growth
end RainbowWindow
