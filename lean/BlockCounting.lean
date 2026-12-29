import FiniteCounting
import GapSplice

namespace RainbowWindow

abbrev Word (α : Type) := Nat → α
variable {α : Type} {c : α} {a u v w : Word α} {k d e m n : Nat}
  {P Q : Word α → Prop}

/-- A fixed padding value makes equality of functions coincide with
equality of finite words. The padding is never inspected by a test. -/
def Padded (c : α) (n : Nat) (w : Word α) : Prop := ∀ i, n ≤ i → w i = c

def cut (c : α) (n : Nat) (w : Word α) : Word α :=
  fun i => if i < n then w i else c

def shift (d : Nat) (w : Word α) : Word α := fun i => w (d+i)

def Front (a : Word α) (k : Nat) (w : Word α) : Prop :=
  ∀ i, i < k → w i = a i

def Hit (k j : Nat) (w : Word α) : Prop := Rainbow w j (j+k)

def LocalOn (n : Nat) (P : Word α → Prop) : Prop :=
  ∀ u v, (∀ i, i < n → u i = v i) → (P u ↔ P v)

def Closed (c : α) (k d : Nat) (P : Word α → Prop) (w : Word α) : Prop :=
  Padded c (d+k) w ∧ P w

def ExtendsFrom (c : α) (a : Word α) (k d : Nat) (P : Word α → Prop) :=
  Closed c k d (fun w => Front a k w ∧ P w)

theorem cut_padded (c : α) (n : Nat) (w : Word α) : Padded c n (cut c n w) :=
  fun i hi => by simp [cut, Nat.not_lt.mpr hi]

theorem padded_ext (hu : Padded c n u) (hv : Padded c n v)
    (h : ∀ i, i < n → u i = v i) : u = v := by
  funext i
  by_cases hi : i < n
  · exact h i hi
  · exact (hu i (by omega)).trans (hv i (by omega)).symm

theorem hit_shift (k d j : Nat) (w : Word α) :
    Hit k j (shift d w) ↔ Hit k (d+j) w := rainbow_translate w d k j

theorem hit_local {j : Nat} (h : j ≤ d) : LocalOn (d+k) (Hit (α := α) k j) := by
  intro u v eq
  exact rainbow_congr (fun i _ hi => eq i (by omega))

theorem local_front (hP : LocalOn (d+k) P) :
    LocalOn (d+k) (fun w => Front a k w ∧ P w) := by
  intro u v he
  have hf : Front a k u ↔ Front a k v := by
    unfold Front
    exact ⟨fun h i hi => (he i (by omega)).symm.trans (h i hi),
           fun h i hi => (he i (by omega)).trans (h i hi)⟩
  exact and_congr hf (hP u v he)

theorem front_hit (ha : Rainbow a 0 k) (hf : Front a k w) : Rainbow w 0 k :=
  (rainbow_congr (fun i _ hi => hf i hi)).mpr ha

/-- Pasting starts at the shared window, not after it. -/
def paste (d : Nat) (u v : Word α) : Word α :=
  fun i => if i < d then u i else v (i-d)

theorem shift_paste (d : Nat) (u v : Word α) : shift d (paste d u v) = v := by
  funext i
  simp [shift, paste, Nat.not_lt.mpr (Nat.le_add_right d i), show d+i-d=i by omega]

theorem paste_agree (hf : Front (shift d u) k v) (i : Nat) (hi : i < d+k) :
    paste d u v i = u i := by
  unfold paste
  split
  · rfl
  · exact (hf (i-d) (by omega)).trans (congrArg u (by omega : d+(i-d)=i))

/-- The essential gluing lemma. Count the left pieces and then the
right pieces matching each left piece. No independence is assumed. -/
theorem counts_paste (loc : LocalOn (d+k) P) (hp : Counts (Closed c k d P) m)
    (hq : ∀ u, Closed c k d P u → Counts (ExtendsFrom c (shift d u) k e Q) n) :
    Counts (Closed c k (d+e) (fun w => P w ∧ Q (shift d w))) (m*n) := by
  apply hp.fibres (cut c (d+k))
  · intro w hw
    exact ⟨cut_padded _ _ _, (loc _ w (fun i hi => by simp [cut,hi])).mpr hw.2.1⟩
  intro u hu
  apply (hq u hu).transport (paste d u)
  · intro v hv
    have hag := paste_agree hv.2.1
    refine ⟨⟨?_, (loc _ u hag).mpr hu.2, ?_⟩, ?_⟩
    · intro i hi
      simpa only [paste, if_neg (show ¬ i < d by omega)] using hv.1 (i-d) (by omega)
    · rw [shift_paste]
      exact hv.2.2
    · apply padded_ext (cut_padded _ _ _) hu.1
      intro i hi
      simpa [cut,hi] using hag i hi
  · intro v v' _ _ h
    simpa only [shift_paste] using congrArg (shift d) h
  · rintro w ⟨hw,hcut⟩
    refine ⟨shift d w, ⟨?_,?_, hw.2.2⟩, ?_⟩
    · intro i hi
      exact hw.1 (d+i) (by omega)
    · intro i hi
      rw [← hcut]
      simp [shift,cut,hi]
    · funext i
      unfold paste
      split
      · rename_i hi
        rw [← hcut]
        simp [cut,show i<d+k by omega]
      · exact congrArg w (by omega : d+(i-d)=i)

theorem counts_extend (loc : LocalOn (d+k) P)
    (hp : Counts (ExtendsFrom c a k d P) m)
    (hq : ∀ u, ExtendsFrom c a k d P u → Counts (ExtendsFrom c (shift d u) k e Q) n) :
    Counts (ExtendsFrom c a k (d+e) (fun w => P w ∧ Q (shift d w))) (m*n) := by
  apply (counts_paste (local_front loc) hp hq).congr
  intro w
  exact and_congr_right' and_assoc

/-- A rainbow frame enumerates the entire alphabet without repetition. -/
theorem frame_counts (ha : Rainbow a 0 k) : Counts (fun _ : α => True) k := by
  refine ⟨(List.range k).map a, ?_, ?_, by simp⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj ne he
    exact ne (ha.2 _ _ (Nat.zero_le _) (List.mem_range.mp hi)
      (Nat.zero_le _) (List.mem_range.mp hj) he)
  · intro x
    obtain ⟨i,_,hi,hx⟩ := ha.1 x
    exact iff_true_intro (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,hx⟩)

theorem counts_no_extension (c : α) (a : Word α) (k : Nat) :
    Counts (ExtendsFrom c a k 0 (fun _ => True)) 1 := by
  unfold ExtendsFrom Closed
  rw [Nat.zero_add]
  apply counts_single (cut c k a)
  · exact ⟨cut_padded _ _ _,fun i hi => by simp [cut,hi],trivial⟩
  · intro w hw
    apply padded_ext hw.1 (cut_padded _ _ _)
    intro i hi
    simpa [cut,hi] using hw.2.1 i hi

theorem counts_one_extension {q : Nat} (alphabet : Counts (fun _ : α => True) q)
    (c : α) (a : Word α) (k : Nat) :
    Counts (ExtendsFrom c a k 1 (fun _ => True)) q := by
  let add (b : α) (i : Nat) := if i < k then a i else if i = k then b else c
  apply alphabet.transport add
  · intro b _
    exact ⟨fun i hi => by simp [add,show ¬ i<k by omega,show i≠k by omega],
      fun i hi => by simp [add,hi],trivial⟩
  · intro x y _ _ h
    simpa [add] using congrFun h k
  · intro w hw
    refine ⟨w k,trivial,?_⟩
    funext i
    by_cases hi : i < k
    · simp [add,hi,hw.2.1 i hi]
    by_cases he : i = k
    · simp [add,he]
    · simp [add,hi,he,hw.1 i (by omega)]

theorem counts_extensions {q : Nat} (alphabet : Counts (fun _ : α => True) q)
    (c : α) (a : Word α) (k d : Nat) :
    Counts (ExtendsFrom c a k d (fun _ => True)) (q^d) := by
  induction d with
  | zero => simpa using counts_no_extension c a k
  | succ d ih =>
    rw [Nat.pow_succ]
    have t := counts_extend (Q := fun _ => True) (fun _ _ _ => Iff.rfl) ih
      (fun u _ => counts_one_extension alphabet c (shift d u) k)
    simpa [ExtendsFrom,Closed] using t

theorem counts_block (ha : Rainbow a 0 k) (c : α) (d : Nat) (P : Word α → Prop) :
    Counts (ExtendsFrom c a k d P) (sizeOfSet (ExtendsFrom c a k d P)) :=
  (counts_extensions (frame_counts ha) c a k d).restrict
    (fun _ h => ⟨h.1,h.2.1,trivial⟩)

#print axioms cut_padded
#print axioms padded_ext
#print axioms hit_shift
#print axioms hit_local
#print axioms local_front
#print axioms front_hit
#print axioms shift_paste
#print axioms paste_agree
#print axioms counts_paste
#print axioms counts_extend
#print axioms frame_counts
#print axioms counts_no_extension
#print axioms counts_one_extension
#print axioms counts_extensions
#print axioms counts_block
end RainbowWindow
