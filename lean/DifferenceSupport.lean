import MixedDifference

namespace RainbowWindow
variable {α : Type} {a w : Word α} {k j d : Nat} {S : Nat → Prop} {U : List Nat}

/-- The two neighboring short windows of a desired hit must be distinct. -/
def Vertex (d : Nat) (S : Nat → Prop) (j : Nat) :=
  (j ≤ d ∧ S j) ∨ (0 < j ∧ S (j-1))

def Flanked (d : Nat) (S : Nat → Prop) (j : Nat) :=
  0 < j ∧ S (j-1) ∧ j < d ∧ S (j+1)

theorem vertex_pair (hj : j ≤ d) :
    (Vertex d S j ∧ Vertex d S (j+1)) ↔ (S j ∨ Flanked d S j) := by
  constructor
  · rintro ⟨h,t⟩
    rcases h with ⟨_,hs⟩ | ⟨p,prev⟩
    · exact Or.inl hs
    rcases t with ⟨l,next⟩ | ⟨_,hs⟩
    · exact Or.inr ⟨p,prev,l,next⟩
    · exact Or.inl (by simpa using hs)
  · rintro (hs | ⟨p,prev,l,next⟩)
    · exact ⟨Or.inl ⟨hj,hs⟩,Or.inr ⟨by omega,by simpa using hs⟩⟩
    · exact ⟨Or.inr ⟨p,prev⟩,Or.inl ⟨l,next⟩⟩

/-- With at most one spare letter, prescribe all (k-1)-distinctness
indicators by using a (k-1)-letter subalphabet. -/
theorem realize_vertices (ha : Rainbow a 0 k) (hk : 3 ≤ k) (d : Nat) (V : Nat → Prop) :
    ∃ w : Word α, ∀ j, j ≤ d → (DistinctAt (k-1) j w ↔ V j) := by
  have small := standard_frame (by omega : 0 < k-1)
  obtain ⟨u,hu⟩ := realize_flags small (by omega) d V
  let w := fun i => a (u i).val
  refine ⟨w,?_⟩
  intro j hj
  apply Iff.trans _ (hu j hj)
  constructor
  · intro h
    apply distinct_hit small
    intro i p il ih pl ph eq
    exact h i p il ih pl ph (congrArg (fun x : Fin (k-1) => a x.val) eq)
  · intro h i p il ih pl ph he
    have hi := (u i).isLt
    have hp := (u p).isLt
    have eq := ha.2 (u i).val (u p).val (by omega) (by omega) (by omega) (by omega) he
    exact h.2 i p il ih pl ph (Fin.ext eq)

/-- Set arbitrary bits on the active sites while preserving every site
of the active mask. No other tests need to be prescribed in advance. -/
theorem prescribe_active (ha : Rainbow a 0 k) (hk : 2 ≤ k)
    (inc : ∀ j, j ≤ d → S j → Active k j w) :
    ∃ v : Word α, Flags k d S v ∧ ∀ j, Active k j v ↔ Active k j w := by
  have fix (u : Word α) (j : Nat) (h : S j → Active k j u) :
      ∃ v : Word α, (Hit k j v ↔ S j) ∧ (∀ p, Active k p v ↔ Active k p u) ∧
        (∀ p, p<j → (Hit k p v ↔ Hit k p u)) := by
    by_cases eq : Hit k j u ↔ S j
    · exact ⟨u,eq,fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    have act : Active k j u := by
      by_cases hit : Hit k j u
      · exact hit_active hk hit
      by_cases mark : S j
      · exact h mark
      · exact False.elim (eq (iff_of_false hit mark))
    refine ⟨toggle k j u,?_,fun p => toggle_active ha hk p j u,
      fun p hp => toggle_hit_other ha hk (by omega : p≠j) u⟩
    rw [toggle_hit_self ha hk act]
    by_cases hit : Hit k j u
    · exact iff_of_false (fun he => he hit) (fun mark => eq (iff_of_true hit mark))
    · exact iff_of_true hit (Classical.byContradiction (fun hm => eq (iff_of_false hit hm)))
  induction d with
  | zero =>
    obtain ⟨v,hv,eq,_⟩ := fix w 0 (inc _ (by omega))
    exact ⟨v,fun j hj => by rwa [show j=0 by omega],eq⟩
  | succ d ih =>
    obtain ⟨u,hu,eq⟩ := ih (fun j hj => inc j (by omega))
    obtain ⟨v,hv,eq',early⟩ := fix u (d+1) (fun h => (eq _).mpr (inc _ (by omega) h))
    refine ⟨v,?_,fun j => (eq' j).trans (eq j)⟩
    intro j hj
    by_cases e : j = d+1
    · subst j; exact hv
    · exact (early j (by omega)).trans (hu j (by omega))

/-- Simultaneously minimize all switches, including those at the boundary. -/
theorem minimal_active_mask (ha : Rainbow a 0 k) (hk : 3 ≤ k) (d : Nat)
    (S : Nat → Prop) :
    ∃ v : Word α, Flags k d S v ∧
      ∀ j, j ≤ d → (Active k j v ↔ S j ∨ Flanked d S j) := by
  obtain ⟨w,hw⟩ := realize_vertices ha hk (d+1) (Vertex d S)
  have hm (j : Nat) (hj : j ≤ d) : Active k j w ↔ S j ∨ Flanked d S j :=
    (and_congr (hw j (by omega)) (hw (j+1) (by omega))).trans (vertex_pair hj)
  obtain ⟨v,hv,t⟩ := prescribe_active (S:=S) (d:=d) ha (by omega)
    (fun j hj h => (hm j hj).mpr (Or.inl h))
  exact ⟨v,hv,fun j hj => (t j).trans (hm j hj)⟩

/-- Precisely the masks with no missing site flanked by two members are
possible as active masks. The criterion includes the empty mask. -/
theorem active_mask_iff (ha : Rainbow a 0 k) (hk : 3 ≤ k) (d : Nat) (S : Nat → Prop) :
    (∃ w : Word α, ∀ j, j ≤ d → (Active k j w ↔ S j)) ↔
      ∀ j, j ≤ d → Flanked d S j → S j := by
  constructor
  · rintro ⟨w,h⟩ j hj ⟨pos,prev,lt,next⟩
    apply (h j hj).mp
    have p := (h (j-1) (by omega)).mpr prev
    have q := (h (j+1) (by omega)).mpr next
    exact ⟨by simpa only [show j-1+1=j by omega] using p.2,q.1⟩
  · intro h
    obtain ⟨w,_,hm⟩ := minimal_active_mask ha hk d S
    exact ⟨w,fun j hj => (hm j hj).trans
      ⟨fun t => t.elim id (h j hj),Or.inl⟩⟩

theorem mixed_nonnegative (ha : Rainbow a 0 k) (hk : 2 ≤ k) (h : ValidList d S U) :
    0 ≤ difference (fibre α k d) S U := by
  rw [mixed_difference ha hk h]
  omega

/-- Sharp support of every mixed difference, not only the full transform. -/
theorem mixed_positive_iff (ha : Rainbow a 0 k) (hk : 3 ≤ k) (h : ValidList d S U) :
    0 < difference (fibre α k d) S U ↔ ∀ j ∈ U, ¬ Flanked d S j := by
  rw [mixed_difference ha (by omega) h]
  have e : (0 : Int) < (restrictedCount α k d S U : Int) ↔
      0 < restrictedCount α k d S U := by omega
  rw [e,restrictedCount,orbitCount_pos ha]
  constructor
  · rintro ⟨w,flags,off⟩ j hj ⟨pos,prev,lt,next⟩
    exact off j hj (flanked_active (by omega) pos ((flags (j-1) (by omega)).mpr prev)
      ((flags (j+1) (by omega)).mpr next))
  · intro none
    obtain ⟨v,hv,hm⟩ := minimal_active_mask ha hk d S
    exact ⟨v,hv,fun j hj act => ((hm j (h.2 _ hj).1).mp act).elim
      (h.2 _ hj).2 (none _ hj)⟩

#print axioms vertex_pair
#print axioms realize_vertices
#print axioms prescribe_active
#print axioms minimal_active_mask
#print axioms active_mask_iff
#print axioms mixed_nonnegative
#print axioms mixed_positive_iff
end RainbowWindow
