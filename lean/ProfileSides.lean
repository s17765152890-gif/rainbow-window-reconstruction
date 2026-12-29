import RankCodes

namespace RainbowWindow
variable {α : Type} {k l d n m : Nat} {a w : Word α} {S : Nat → Prop}

def sideLeft (l : Nat) (S : Nat → Prop) := fun j => S (l-j)
def sideRight (l : Nat) (S : Nat → Prop) := fun j => S (l+j)

def FixedLeft (a : Word α) (k l : Nat) (S : Nat → Prop) (w : Word α) : Prop :=
  Front a k (shift l w) ∧ Flags k l S w

theorem fixed_local (a : Word α) (k l : Nat) (S : Nat → Prop) :
    LocalOn (l+k) (FixedLeft a k l S) := by
  intro u v eq
  have hf : Front a k (shift l u) ↔ Front a k (shift l v) :=
    ⟨fun h i hi => (eq (l+i) (by omega)).symm.trans (h i hi),
     fun h i hi => (eq (l+i) (by omega)).trans (h i hi)⟩
  exact and_congr hf
    ⟨fun h j hj => (hit_local hj u v eq).symm.trans (h j hj),
     fun h j hj => (hit_local hj u v eq).trans (h j hj)⟩

theorem fixed_reverse_iff (c : α) (a w : Word α) (k l : Nat) (S : Nat → Prop) :
    FixedLeft a k l S (backwards c (l+k) w) ↔
    Front (backwards c k a) k w ∧ Flags k l (sideLeft l S) w := by
  constructor
  · rintro ⟨front,flags⟩
    constructor
    · intro i hi
      have h := front (k-1-i) (by omega)
      simpa [shift,backwards,hi,show l+(k-1-i)<l+k by omega,
        show l+k-1-(l+(k-1-i)) = i by omega] using h
    · intro j hj
      have e := (hit_backwards (k := k) c (by omega : l-j ≤ l) w).symm.trans
        (flags (l-j) (by omega))
      rwa [show l-(l-j)=j by omega] at e
  · rintro ⟨front,flags⟩
    constructor
    · intro i hi
      have h := front (k-1-i) (by omega)
      simpa [shift,backwards,hi,show k-1-i<k by omega,show l+k-1-(l+i)=k-1-i by omega,
        show k-1-(k-1-i)=i by omega] using h
    · intro j hj
      have e := flags (l-j) (by omega)
      unfold sideLeft at e
      rw [show l-(l-j)=j by omega] at e
      exact (hit_backwards c hj w).trans e

theorem counts_fixed_left (ha : Rainbow a 0 k) (hk : 0 < k)
    (h : Counts (Code k l (sideLeft l S)) m) :
    Counts (Closed (a 0) k l (FixedLeft a k l S)) m := by
  let c := a 0
  have t := (counts_codes_iff (reverse_frame ha c) hk c _ _ _).mp h
  apply t.transport (backwards c (l+k))
  · intro w hw
    exact ⟨backwards_padded _ _ _,(fixed_reverse_iff c a w k l S).mpr hw.2⟩
  · intro u v hu hv he
    simpa only [backwards_twice hu.1,backwards_twice hv.1] using congrArg (backwards c (l+k)) he
  · intro w hw
    refine ⟨backwards c (l+k) w,⟨backwards_padded _ _ _,?_⟩,backwards_twice hw.1⟩
    apply (fixed_reverse_iff c a _ k l S).mp
    rw [backwards_twice hw.1]
    exact hw.2

/-- A hit anywhere, not necessarily the first, gives two independent codes. -/
theorem orbit_sides (ha : Rainbow a 0 k) (hk : 0 < k) (hl : l ≤ d) (hs : S l)
    (left : Counts (Code k l (sideLeft l S)) m)
    (right : Counts (Code k (d-l) (sideRight l S)) n) :
    Counts (Orbits (d+k) (Flags (α := α) k d S)) (m*n) := by
  have glue := counts_paste (Q := Flags k (d-l) (sideRight l S)) (e := d-l)
    (fixed_local a k l S) (counts_fixed_left ha hk left)
    (fun u hu => (counts_codes_iff (front_hit ha hu.2.1) hk (a 0) _ _ _).mp right)
  rw [show l+(d-l)=d by omega] at glue
  apply counts_orbits_at ha hl (fun _ h => (h l hl).mpr hs)
  · intro u v hu ren j hj
    exact (renamed_flags ren hj).symm.trans (hu j hj)
  apply glue.congr
  intro w
  constructor
  · rintro ⟨pad,⟨front,fl⟩,fr⟩
    refine ⟨pad,front,?_⟩
    intro j hj
    by_cases le : j ≤ l
    · exact fl j le
    · have t := (hit_shift k l (j-l) w).symm.trans (fr (j-l) (by omega))
      unfold sideRight at t
      rwa [show l+(j-l)=j by omega] at t
  · rintro ⟨pad,front,flags⟩
    exact ⟨pad,⟨front,fun j hj => flags j (by omega)⟩,
      fun j hj => (hit_shift k l j w).trans (flags (l+j) (by omega))⟩

noncomputable def codeCount (k d : Nat) (S : Nat → Prop) := sizeOfSet (Code k d S)

theorem counts_codes (ha : Rainbow a 0 k) (hk : 0 < k) (d : Nat) (S : Nat → Prop) :
    Counts (Code k d S) (codeCount k d S) := by
  have h := (counts_codes_iff ha hk (a 0) S d _).mpr (counts_block ha (a 0) d _)
  unfold codeCount
  rw [h.size]
  exact h

theorem codeCount_pos (ha : Rainbow a 0 k) (hk : 2 ≤ k) (h0 : S 0) (d : Nat) :
    0 < codeCount k d S :=
  (counts_codes ha (by omega) d S).pos_iff.mpr (simple_code hk h0 d)

/-- Every possible binary pattern of tests really occurs, independently of k. -/
theorem realize_flags (ha : Rainbow a 0 k) (hk : 2 ≤ k) (d : Nat) (S : Nat → Prop) :
    ∃ w : Word α, Flags k d S w := by
  by_cases any : ∃ l, l ≤ d ∧ S l
  · obtain ⟨l,hl,hs⟩ := any
    have h := orbit_sides ha (by omega) hl hs
      (counts_codes ha (by omega) _ _) (counts_codes ha (by omega) _ _)
    have hp := Nat.mul_pos
      (codeCount_pos (S := sideLeft l S) ha hk (by simpa [sideLeft] using hs) l)
      (codeCount_pos (S := sideRight l S) ha hk (by simpa [sideRight] using hs) (d-l))
    obtain ⟨_,w,hw,_⟩ := h.pos_iff.mp hp
    exact ⟨w,hw⟩
  · refine ⟨fun _ => a 0,?_⟩
    intro j hj
    have bad : ¬ Hit k j (fun _ => a 0) := by
      intro hh
      have := hh.2 j (j+1) (by omega) (by omega) (by omega) (by omega) rfl
      omega
    exact iff_of_false bad (fun h => any ⟨j,hj,h⟩)

#print axioms fixed_local
#print axioms fixed_reverse_iff
#print axioms counts_fixed_left
#print axioms orbit_sides
#print axioms counts_codes
#print axioms codeCount_pos
#print axioms realize_flags
end RainbowWindow
