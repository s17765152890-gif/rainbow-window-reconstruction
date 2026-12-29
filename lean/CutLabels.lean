import RecordCompletion

/-!
After deleting short or redundant negative tests, order the remaining
intervals by increasing left (and hence right) endpoint. Integer labels
give a system of difference constraints for the partial inverse problem.
-/
namespace RainbowWindow
variable {α : Type} {k n t i j u v p q : Nat} {a w : Word α}
  {L R c : Nat → Nat} {H Z : Nat → Nat → Prop}

/-- The t negative tests are an ordered antichain of half-open intervals. -/
structure OrderedFailures (k n t : Nat) (L R : Nat → Nat) : Prop where
  bounds : ∀ i, i<t → L i+k≤R i ∧ R i≤n
  left : ∀ i j, i<j → j<t → L i<L j
  right : ∀ i j, i<j → j<t → R i<R j

def FailureData (t : Nat) (L R : Nat → Nat) (u v : Nat) :=
  ∃ i, i<t ∧ u=L i ∧ v=R i

/-- Nondecreasing labels. A positive interval inside a span forces a cut.
A shared position bounds how many cuts can occur between the endpoints. -/
structure CutLabels (k t : Nat) (L R : Nat → Nat) (H : Nat → Nat → Prop)
    (c : Nat → Nat) : Prop where
  mono : ∀ i j, i≤j → j<t → c i≤c j
  split : ∀ i j, i≤j → j<t → ∀ u v, H u v → L i≤u → v≤R j → c i<c j
  close : ∀ i j, i≤j → j<t → L j<R i → c j+2≤c i+k

theorem OrderedFailures.left_le (f : OrderedFailures k n t L R) (le : i≤j) (endj : j<t) :
    L i≤L j := by
  by_cases eq : i=j
  · simp [eq]
  exact Nat.le_of_lt (f.left i j (by omega) endj)

theorem OrderedFailures.right_le (f : OrderedFailures k n t L R) (le : i≤j) (endj : j<t) :
    R i≤R j := by
  by_cases eq : i=j
  · simp [eq]
  exact Nat.le_of_lt (f.right i j (by omega) endj)

def HasStart (Z : Nat → Nat → Prop) (u : Nat) := ∃ v, Z u v
def Earlier (Z : Nat → Nat → Prop) (u i : Nat) := i<u ∧ HasStart Z i
noncomputable def startIndex (Z : Nat → Nat → Prop) (u : Nat) := sizeOfSet (Earlier Z u)

theorem counts_earlier (Z : Nat → Nat → Prop) (u : Nat) :
    Counts (Earlier Z u) (startIndex Z u) := by
  have all : Counts (fun i => i<u) u :=
    ⟨List.range u,List.nodup_range,fun _ => List.mem_range,List.length_range⟩
  exact all.restrict (fun _ h => h.1)

theorem startIndex_le (Z : Nat → Nat → Prop) (le : u≤v) :
    startIndex Z u ≤ startIndex Z v :=
  ((counts_earlier Z u).embedding (counts_earlier Z v) id
    (fun _ h => ⟨Nat.lt_of_lt_of_le h.1 le,h.2⟩) (fun _ _ _ _ e => e)).1

theorem startIndex_lt (z : Z u p) (lt : u<v) :
    startIndex Z u < startIndex Z v := by
  have e := (counts_earlier Z u).embedding (counts_earlier Z v) id
    (fun _ h => ⟨Nat.lt_trans h.1 lt,h.2⟩) (fun _ _ _ _ e => e)
  apply Nat.lt_of_le_of_ne e.1
  intro eq
  obtain ⟨x,h,e'⟩ := e.2.mp eq u ⟨lt,p,z⟩
  have ne := h.1
  change x=u at e'
  omega

/-- Starts in the interval from u through v account for the label
difference plus one. If their outer intervals overlap they all meet there. -/
theorem overlap_span (hz : Antichain k n Z) (depth : DepthBelow k Z)
    (a : Z u p) (b : Z v q) (le : u≤v) (over : v<p) :
    startIndex Z v+2 ≤ startIndex Z u+k := by
  let mid (i : Nat) := Earlier Z v i ∧ u≤i
  have middle := (counts_earlier Z v).restrict (Q:=mid) (fun _ h => h.1)
  have parts := (counts_earlier Z u).union middle (by
    intro i h g
    exact Nat.not_le_of_lt h.1 g.2)
  have eq : startIndex Z u + sizeOfSet mid = startIndex Z v := by
    apply Counts.unique (parts.congr ?_) (counts_earlier Z v)
    intro i
    constructor
    · rintro (small|inside)
      · exact ⟨Nat.lt_of_lt_of_le small.1 le,small.2⟩
      exact inside.1
    intro h
    by_cases early : i<u
    · exact Or.inl ⟨early,h.2⟩
    exact Or.inr ⟨h,by omega⟩
  obtain ⟨xs,nd,spec,len⟩ := middle
  have nd' : (v::xs).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨fun he => Nat.lt_irrefl v ((spec _).mp he).1.1,nd⟩
  have end_ge {i r : Nat} (z : Z i r) (lo : u≤i) : p≤r := by
    by_cases yes : p≤r
    · exact yes
    have := (hz.maximal z a lo (by omega)).2
    omega
  have used (i : Nat) (hi : i ∈ v::xs) : Occupied Z (v+1) i := by
    rcases List.mem_cons.mp hi with e|h
    · subst i
      have := end_ge b le
      exact ⟨q,b,by omega,by omega⟩
    obtain ⟨⟨lt,r,z⟩,lo⟩ := (spec i).mp h
    have := end_ge z lo
    exact ⟨r,z,by omega,by omega⟩
  have bound := depth _ _ nd' used
  rw [List.length_cons,len] at bound
  omega

/-- Assign each observed failure to a containing maximal failure whose
left endpoint is smallest. These assigned starts are nondecreasing. -/
theorem cut_labels_necessary (f : OrderedFailures k n t L R)
    (hz : Antichain k n Z) (depth : DepthBelow k Z)
    (extendsData : ExtendsData H (FailureData t L R) Z) :
    ∃ c, CutLabels k t L R H c := by
  let good (i s : Nat) := ∃ r, Z s r ∧ s≤L i ∧ R i≤r
  have assigned (i : Nat) : ∃ s, i<t → good i s ∧ ∀ j, j<s → ¬ good i j := by
    by_cases hi : i<t
    · obtain ⟨s,r,z,lo,endr⟩ := extendsData.2 _ _ ⟨i,hi,rfl,rfl⟩
      obtain ⟨x,first⟩ := least_witness (good i) s ⟨r,z,lo,endr⟩
      exact ⟨x,fun _ => first⟩
    exact ⟨0,fun e => False.elim (hi e)⟩
  obtain ⟨s,first⟩ := Classical.axiomOfChoice assigned
  have mono (i j : Nat) (le : i≤j) (hj : j<t) : s i ≤ s j := by
    obtain ⟨⟨_,_,lo,_⟩,minimal⟩ := first i (by omega)
    obtain ⟨⟨r,z,_,endr⟩,_⟩ := first j hj
    by_cases e : s i≤s j
    · exact e
    have := f.right_le le hj
    exact False.elim (minimal (s j) (by omega) ⟨r,z,by omega,by omega⟩)
  refine ⟨fun i => startIndex Z (s i),fun i j le hj => startIndex_le Z (mono i j le hj),?_,?_⟩
  · intro i j le hj u v yes l r
    obtain ⟨⟨p,z,lo,_⟩,_⟩ := first i (by omega)
    obtain ⟨⟨q,y,_,hi⟩,_⟩ := first j hj
    apply startIndex_lt z
    have := mono i j le hj
    by_cases e : s i=s j
    · exact False.elim (extendsData.1 u v yes ⟨s j,q,y,by omega,by omega⟩)
    omega
  · intro i j le hj meet
    obtain ⟨⟨p,z,_,hi⟩,_⟩ := first i (by omega)
    obtain ⟨⟨q,y,lo,_⟩,_⟩ := first j hj
    exact overlap_span hz depth z y (mono i j le hj) (by omega)

#print axioms OrderedFailures.left_le
#print axioms OrderedFailures.right_le
#print axioms counts_earlier
#print axioms startIndex_le
#print axioms startIndex_lt
#print axioms overlap_span
#print axioms cut_labels_necessary
end RainbowWindow
