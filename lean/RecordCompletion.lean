import IntervalDepth

namespace RainbowWindow
variable {α : Type} {Z H F : Nat → Nat → Prop} {k n i j : Nat} {a w : Word α}

def OntoInterval (w : Word α) (i j : Nat) := ∀ x, Occurs w i j x

/-- All sufficiently long inclusion-maximal intervals missing a colour. -/
def MaximalBad (k n : Nat) (w : Word α) (u v : Nat) :=
  u+k≤v ∧ v≤n ∧ ¬ OntoInterval w u v ∧
    ∀ i j, i≤u → v≤j → j≤n → ¬ OntoInterval w i j → u=i ∧ v=j

theorem maximal_antichain (k n : Nat) (w : Word α) :
    Antichain k n (MaximalBad k n w) :=
  ⟨fun m => ⟨m.1,m.2.1⟩,fun a b l r => a.2.2.2 _ _ l r b.2.1 b.2.2.1⟩

theorem maximal_record (k n : Nat) (w : Word α) :
    FullRecord k n (MaximalBad k n w) w := by
  intro i j len last
  constructor
  · rintro yes ⟨u,v,z,l,r⟩
    apply z.2.2.1
    intro x
    obtain ⟨p,lo,hi,e⟩ := yes x
    exact ⟨p,by omega,by omega,e⟩
  intro good
  change OntoInterval w i j
  apply Classical.byContradiction
  intro no
  let Q (t : Nat) := ∃ u v, u≤i ∧ j≤v ∧ v≤n ∧ ¬ OntoInterval w u v ∧ t=n-(v-u)
  obtain ⟨t,⟨u,v,l,r,badend,fail,eq⟩,min⟩ :=
    least_witness Q (n-(j-i)) ⟨i,j,by omega,by omega,last,no,rfl⟩
  apply good
  refine ⟨u,v,⟨by omega,badend,fail,?_⟩,l,r⟩
  intro x y low high endy miss
  have bound : ¬ n-(y-x)<t :=
    fun lt => min _ lt ⟨x,y,by omega,by omega,endy,miss,rfl⟩
  omega

/-- Partial binary data on arbitrary intervals, after stripping short
negative tests and rejecting any short positive test. -/
def Consistent (H F : Nat → Nat → Prop) (w : Word α) :=
  (∀ i j, H i j → OntoInterval w i j) ∧
  (∀ i j, F i j → ¬ OntoInterval w i j)

def ExtendsData (H F Z : Nat → Nat → Prop) :=
  (∀ i j, H i j → ¬ InBad Z i j) ∧
  (∀ i j, F i j → InBad Z i j)

theorem partial_coverage_iff (ha : Rainbow a 0 k) (hk : 2≤k)
    (valid : ∀ i j, H i j ∨ F i j → i+k≤j ∧ j≤n) :
    (∃ w : Word α, Consistent H F w) ↔
      ∃ Z, Antichain k n Z ∧ DepthBelow k Z ∧ ExtendsData H F Z := by
  constructor
  · rintro ⟨w,pos,neg⟩
    have g := maximal_record k n w
    have h := maximal_antichain k n w
    refine ⟨_,h,interval_necessary ha h g,?_,?_⟩
    · intro i j yes
      obtain ⟨l,r⟩ := valid i j (Or.inl yes)
      exact (g i j l r).mp (pos _ _ yes)
    intro i j no
    obtain ⟨l,r⟩ := valid i j (Or.inr no)
    exact Classical.byContradiction (fun free => neg _ _ no ((g i j l r).mpr free))
  rintro ⟨Z,h,depth,pos,neg⟩
  obtain ⟨w,g⟩ := interval_sufficient ha hk h depth
  refine ⟨w,?_,?_⟩
  · intro i j yes
    obtain ⟨l,r⟩ := valid i j (Or.inl yes)
    exact (g i j l r).mpr (pos _ _ yes)
  intro i j no
  obtain ⟨l,r⟩ := valid i j (Or.inr no)
  exact fun hit => (g i j l r).mp hit (neg _ _ no)

#print axioms maximal_antichain
#print axioms maximal_record
#print axioms partial_coverage_iff
end RainbowWindow
