import Classification

namespace RainbowWindow
variable {α : Type} {a w v : Word α} {m k d p q j : Nat} {x : α}

/-- Here m can differ from the alphabet size. Repetitions are allowed. -/
def Covers (m j : Nat) (w : Word α) : Prop := ∀ x, Occurs w j (j+m) x

def CoverRigid (w : Word α) (m d : Nat) : Prop :=
  ∀ v : Word α, (∀ j, j ≤ d → (Covers m j w ↔ Covers m j v)) →
    Renamed (d+m) w v

theorem covers_congr (eq : ∀ i, j ≤ i → i < j+m → w i = v i) :
    Covers m j w ↔ Covers m j v := by
  constructor <;> intro h y <;> obtain ⟨i,il,ih,he⟩ := h y
  · exact ⟨i,il,ih,(eq i il ih).symm.trans he⟩
  · exact ⟨i,il,ih,(eq i il ih).trans he⟩

theorem covers_length (ha : Rainbow a 0 k) (hw : Covers m j w) : k ≤ m := by
  obtain ⟨xs,nd,hx,len⟩ := frame_counts ha
  have h : xs ⊆ letters (shift j w) m := fun {y} _ =>
    (letters_mem _ _ _).mpr ((offset_occurs w j m y).mpr (hw y))
  simpa [len,letters] using nodup_le_of_subset nd h

theorem covers_iff_hit (ha : Rainbow a 0 k) (k' : k = m) :
    Covers m j w ↔ Hit m j w := by
  subst m
  refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
  intro i p il ih pl ph he
  by_cases e : i=p
  · exact e
  obtain ⟨xs,nd,_,len⟩ := frame_counts ha
  have hm : i-j ∈ List.range k := List.mem_range.mpr (by omega)
  let ys := ((List.range k).erase (i-j)).map (shift j w)
  have sub : xs ⊆ ys := by
    intro y _
    obtain ⟨q,ql,qh,hy⟩ := h y
    apply List.mem_map.mpr
    by_cases z : q=i
    · subst q
      exact ⟨p-j,List.nodup_range.mem_erase_iff.mpr ⟨by omega,List.mem_range.mpr (by omega)⟩,
        by simpa [shift,show j+(p-j)=p by omega] using he.symm.trans hy⟩
    · exact ⟨q-j,List.nodup_range.mem_erase_iff.mpr ⟨by omega,List.mem_range.mpr (by omega)⟩,
        by simpa [shift,show j+(q-j)=q by omega] using hy⟩
  have := nodup_le_of_subset nd sub
  simp only [len,ys,List.length_map,List.length_erase_of_mem hm,List.length_range] at this
  omega

theorem at_least_three (ha : Rainbow a 0 k) (hk : 3 ≤ k) (x y : α) :
    ∃ z, z ≠ x ∧ z ≠ y := by
  obtain ⟨xs,nd,_,len⟩ := frame_counts ha
  apply Classical.byContradiction
  intro no
  have sub : xs ⊆ [x,y] := by
    intro z _
    by_cases h : z=x
    · simp [h]
    by_cases g : z=y
    · simp [g]
    exact False.elim (no ⟨z,h,g⟩)
  have := nodup_le_of_subset nd sub
  simp only [len,List.length_cons,List.length_nil] at this
  omega

theorem longer_repeat (ha : Rainbow a 0 k) (hm : k < m) (w : Word α) :
    ∃ p q, p < q ∧ q < m ∧ w p = w q := by
  apply Classical.byContradiction
  intro no
  have hu : DistinctAt m 0 w := by
    intro i j il ih jl jh he
    by_cases a : i<j
    · exact False.elim (no ⟨i,j,a,by omega,he⟩)
    by_cases b : j<i
    · exact False.elim (no ⟨j,i,b,by omega,he.symm⟩)
    omega
  have bound := (counts_distinct hu).embedding (frame_counts ha) id
    (fun _ _ => trivial) (fun _ _ _ _ h => h)
  omega

def replaceAt (w : Word α) (p : Nat) (x : α) : Word α :=
  fun i => if i=p then x else w i

theorem missing_after_replace {y : α} (ne : x ≠ y) (miss : ¬ Occurs w j (j+m) y) :
    ¬ Covers m j (replaceAt w p x) := by
  intro h
  obtain ⟨i,il,ih,he⟩ := h y
  by_cases e : i=p
  · exact ne (by simpa [replaceAt,e] using he)
  · exact miss ⟨i,il,ih,by simpa [replaceAt,e] using he⟩

theorem renamed_eq (h : Renamed m w v) (hp : p<m) (hq : q<m) :
    w p = w q ↔ v p = v q := by
  obtain ⟨f,fi,_,hf⟩ := h
  rw [← hf p hp,← hf q hq]
  exact ⟨congrArg f,fi _ _⟩

/-- If a repeated position can be recolored without filling any failed
window, rigidity forces the proposed color to be the original one. -/
theorem repeated_forced (rig : CoverRigid w m d) (lt : p < q) (endq : q < m)
    (he : w p = w q)
    (safe : ∀ j, j ≤ d → j ≤ p → ¬ Covers m j w →
      ∃ y, x ≠ y ∧ ¬ Occurs w j (j+m) y) : x = w p := by
  have eq (j : Nat) (hj : j ≤ d) : Covers m j w ↔ Covers m j (replaceAt w p x) := by
    by_cases le : j ≤ p
    · constructor
      · intro h y
        obtain ⟨i,il,ih,hy⟩ := h y
        by_cases e : i=p
        · subst i
          exact ⟨q,by omega,by omega,by simpa [replaceAt,show q≠p by omega] using he.symm.trans hy⟩
        · exact ⟨i,il,ih,by simpa [replaceAt,e] using hy⟩
      · intro h
        apply Classical.byContradiction
        intro g
        obtain ⟨y,ne,miss⟩ := safe j hj le g
        exact missing_after_replace ne miss h
    · exact covers_congr (fun i il _ => by simp [replaceAt,show i≠p by omega])
  have h := (renamed_eq (rig _ eq) (by omega : p < d+m) (by omega : q<d+m)).mp he
  exact (by simpa [replaceAt,show q≠p by omega] using h : x=w q).trans he.symm

theorem missing_if_bad (h : ¬ Covers m j w) : ∃ y, ¬ Occurs w j (j+m) y := by
  apply Classical.byContradiction
  intro no
  exact h (fun y => Classical.byContradiction (fun g => no ⟨y,g⟩))

theorem cover_start (ha : Rainbow a 0 k) (hk : 3 ≤ k) (hm : 2 ≤ m)
    (rig : CoverRigid w m d) : Covers m 0 w := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨y,hy⟩ := missing_if_bad bad
  have force (x : α) (ne : x ≠ y) : w 0 = w 1 ↔ x = w 1 := by
    have h (j : Nat) (_ : j ≤ d) : Covers m j w ↔ Covers m j (replaceAt w 0 x) := by
      by_cases z : j=0
      · subst j; exact iff_of_false bad (missing_after_replace ne hy)
      · exact covers_congr (fun i il _ => by simp [replaceAt,show i≠0 by omega])
    simpa [replaceAt] using renamed_eq (rig _ h) (by omega : 0<d+m) (by omega : 1<d+m)
  have ne : w 1 ≠ y := fun e => hy ⟨1,by omega,by omega,e⟩
  have same := (force (w 1) ne).mpr rfl
  obtain ⟨x,hx,g⟩ := at_least_three ha hk (w 1) y
  exact hx ((force x g).mp same)

#print axioms covers_congr
#print axioms covers_length
#print axioms covers_iff_hit
#print axioms at_least_three
#print axioms longer_repeat
#print axioms missing_after_replace
#print axioms renamed_eq
#print axioms repeated_forced
#print axioms missing_if_bad
#print axioms cover_start
end RainbowWindow
