import ArcGraphs

namespace RainbowWindow
variable {α : Type} {n k i j : Nat} {a w f : Word α} {E Z : Diagram}

/-- A source at zero starts a fresh chain. A positive source copies
the letter at the previous position on that chain. -/
def arcLetter (f w : Word α) (i j : Nat) :=
  if i=0 then f j else w (i-1)

def Along (E : Diagram) (f w : Word α) (r : Nat) : Prop :=
  ∀ i j, j<r → E i j → w j=arcLetter f w i j

theorem ArcGraph.follow (h : ArcGraph n k E) (f : Word α) (r : Nat) (le : r≤n) :
    ∃ w, Along E f w r := by
  induction r with
  | zero => exact ⟨f,by intro i j lt; omega⟩
  | succ r ih =>
    obtain ⟨w,old⟩ := ih (by omega)
    obtain ⟨i,e⟩ := h.head r le
    let v : Word α := fun t => if t=r then arcLetter f w i r else w t
    have before (t : Nat) (lt : t<r) : v t=w t := by simp [v,show t≠r by omega]
    refine ⟨v,?_⟩
    intro u t lt g
    have lo := (h.bounds g).1
    have eq : arcLetter f v u t=arcLetter f w u t := by
      by_cases zero : u=0
      · simp [arcLetter,zero]
      simp only [arcLetter,zero,if_false]
      exact before _ (by omega)
    rw [eq]
    by_cases same : t=r
    · subst t
      have ui := h.incoming g e le
      subst u
      simp [v]
    rw [before t (by omega)]
    exact old _ _ (by omega) g

/-- Interlacing chains cannot acquire the same letter. A hypothetical
first interior copy either has a more recent predecessor, contradicting
minimality, or violates a shorter gap already certified by induction. -/
theorem ArcGraph.clean (h : ArcGraph n k E) (along : Along E f w n)
    (inj : ∀ j t, E 0 j → E 0 t → f j=f t → j=t) (e : E i j) :
    ¬ Occurs w i j (arcLetter f w i j) := by
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    obtain ⟨_,last⟩ := h.bounds e
    rintro ⟨t,lo,hi,same⟩
    let P (u : Nat) := i≤u ∧ u<j ∧ w u=arcLetter f w i j
    obtain ⟨u,⟨l,r,eq⟩,mn⟩ := least_witness P t ⟨lo,hi,same⟩
    obtain ⟨p,g⟩ := h.head u (by omega)
    have pu := (h.bounds g).1
    have cols := (along p u (by omega) g).symm.trans eq
    by_cases gt : i<p
    · have ne : p≠0 := by omega
      have ce : w (p-1)=arcLetter f w i j := by
        simpa only [arcLetter,ne,if_false] using cols
      exact mn (p-1) (by omega) ⟨by omega,by omega,ce⟩
    by_cases lt : p<i
    · have ne : i≠0 := by omega
      have ce : w (i-1)=arcLetter f w p u := by
        simpa only [arcLetter,ne,if_false] using cols.symm
      exact ih u r g ⟨i-1,by omega,by omega,ce⟩
    have ip : p=i := by omega
    subst p
    by_cases pos : 0<i
    · have := h.outgoing e g pos
      omega
    have zero : i=0 := by omega
    subst i
    have := inj u j g e (by simpa [arcLetter] using cols)
    omega

theorem ArcGraph.realize (h : ArcGraph n k E) (ha : Rainbow a 0 k) :
    ∃ w : Word α, OntoInterval w 0 n ∧ Arc n w=E := by
  obtain ⟨f,inj,surj⟩ := h.root_bijection ha
  obtain ⟨w,along⟩ := h.follow f n (Nat.le_refl n)
  have hit : OntoInterval w 0 n := by
    intro x
    obtain ⟨j,e,eq⟩ := surj x
    have fin := (h.bounds e).2
    have ne : j≠n := fun g => h.full (g ▸ e)
    have lt : j<n := by omega
    exact ⟨j,by omega,lt,(along 0 j lt e).trans (by simpa [arcLetter] using eq)⟩
  have into (i j : Nat) (e : E i j) : Arc n w i j := by
    obtain ⟨lo,fin⟩ := h.bounds e
    refine ⟨lo,fin,_,h.clean along inj e,?_,fun lt => along i j lt e⟩
    intro pos
    simp [arcLetter,show i≠0 by omega]
  refine ⟨w,hit,?_⟩
  funext i j
  apply propext
  refine ⟨?_,into i j⟩
  intro e
  by_cases lt : j<n
  · obtain ⟨s,g⟩ := h.head j lt
    rwa [e.incoming (into _ _ g) lt]
  have fin := e.2.1
  have jn : j=n := by omega
  subst j
  have pos : 0<i := by
    by_cases z : i=0
    · subst i; exact False.elim (e.missing hit)
    omega
  obtain ⟨t,g⟩ := h.tail i pos e.1
  have eq := e.outgoing (into _ _ g) pos
  exact eq.symm ▸ g

/-- A reduced graph encodes a word with a prescribed exact record if and
only if it has the required degrees and satisfies the two arc conditions. -/
theorem arc_inverse (ha : Rainbow a 0 k) (hz : Antichain 0 n Z) :
    (∃ w : Word α, OntoInterval w 0 n ∧ FullRecord 0 n Z w ∧ Arc n w=E) ↔
       ArcGraph n k E ∧ ArcCover Z E := by
  constructor
  · rintro ⟨w,pos,recd,rfl⟩
    exact ⟨arc_graph ha pos,(full_record_arcs hz).mp recd⟩
  rintro ⟨h,g⟩
  obtain ⟨w,pos,eq⟩ := h.realize ha
  exact ⟨w,pos,(full_record_arcs hz).mpr (by rwa [eq]),eq⟩

#print axioms ArcGraph.follow
#print axioms ArcGraph.clean
#print axioms ArcGraph.realize
#print axioms arc_inverse
end RainbowWindow
