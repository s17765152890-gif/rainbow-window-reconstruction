import Reservations

/-!
A half-open interval [u,v) in the word corresponds to the positions
u+1,...,v of the construction, which has a dummy at zero. Z consists of
the maximal failed intervals of length at least the alphabet size.
-/
namespace RainbowWindow
variable {α : Type} {Z : Nat → Nat → Prop} {k n i j p u v s t : Nat} {a w : Word α}

structure Antichain (k n : Nat) (Z : Nat → Nat → Prop) : Prop where
  bounds : ∀ {u v}, Z u v → u+k≤v ∧ v≤n
  maximal : ∀ {u v s t}, Z u v → Z s t → s≤u → v≤t → u=s ∧ v=t

def Occupied (Z : Nat → Nat → Prop) (p u : Nat) :=
  ∃ v, Z u v ∧ u<p ∧ p≤v

def DepthBelow (k : Nat) (Z : Nat → Nat → Prop) :=
  ∀ p (xs : List Nat), xs.Nodup → (∀ u, u ∈ xs → Occupied Z p u) → xs.length < k

def InBad (Z : Nat → Nat → Prop) (i j : Nat) :=
  ∃ u v, Z u v ∧ u≤i ∧ j≤v

/-- An exact record at every width. Shorter intervals fail automatically. -/
def FullRecord (k n : Nat) (Z : Nat → Nat → Prop) (w : Word α) :=
  ∀ i j, i+k≤j → j≤n → ((∀ x, Occurs w i j x) ↔ ¬ InBad Z i j)

theorem Antichain.right (h : Antichain k n Z) (a : Z u v) (b : Z u t) : v=t := by
  by_cases le : v≤t
  · exact (h.maximal a b (by omega) le).2
  exact (h.maximal b a (by omega) (by omega)).2.symm

theorem Antichain.left (h : Antichain k n Z) (a : Z u v) (b : Z s v) : u=s := by
  by_cases le : s≤u
  · exact (h.maximal a b le (by omega)).1
  exact (h.maximal b a (by omega) (by omega)).1.symm

theorem Occupied.before (h : Occupied Z p u) : u<p := by
  obtain ⟨_,_,e,_⟩ := h
  exact e

theorem release_end (h : Releases (Occupied Z) p u) : Z u (p-1) := by
  obtain ⟨⟨v,z,lt,le⟩,abs⟩ := h
  have ne : ¬ p≤v := fun e => abs ⟨v,z,by omega,e⟩
  rwa [show p-1=v by omega]

theorem Antichain.returns (h : Antichain k n Z) (hk : 2≤k) (z : Z u v) :
    Releases (Occupied Z) (v+1) u := by
  have := (h.bounds z).1
  refine ⟨⟨v,z,by omega,by omega⟩,?_⟩
  rintro ⟨r,hr,_,ge⟩
  have := h.right z hr
  omega

theorem interval_reservations (h : Antichain k n Z) (depth : DepthBelow k Z) :
    Reservations k k (Occupied Z) := by
  refine ⟨fun e => Occupied.before e,?_,?_,?_,?_,depth⟩
  · rintro p u v ⟨r,z,_,le⟩ lt last
    exact ⟨r,z,lt,by omega⟩
  · intro p u v e f
    exact h.left (release_end e) (release_end f)
  · intro p u e
    have := (h.bounds (release_end e)).1
    have := Occupied.before e.1
    omega
  · intro p
    classical
    let xs := (List.range p).filter (fun u => decide (Occupied Z p u))
    refine ⟨xs,List.nodup_range.sublist List.filter_sublist,?_⟩
    intro u
    simp only [xs,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨And.right,fun e => ⟨e.before,e⟩⟩

theorem reserved_misses (h : Follows k (Occupied Z) w (n+1))
    (last : j≤n) (bad : InBad Z i j) : ¬ ∀ x, Occurs (shift 1 w) i j x := by
  obtain ⟨u,v,z,lo,hi⟩ := bad
  intro all
  obtain ⟨r,l,t,eq⟩ := all (w u)
  exact (h (1+r) (by omega)).1 u ⟨v,z,by omega,by omega⟩ eq.symm

theorem uncovered_free (h : Antichain k n Z) (hk : 2≤k)
    (g : Follows k (Occupied Z) w (n+1)) (last : j≤n) (free : ¬ InBad Z i j)
    {x : α} (miss : ¬ Occurs w (i+1) (j+1) x) (l : i<p) (r : p≤j) :
    FreeSlot (Occupied Z) w p x := by
  rintro u ⟨v,z,lo,hi⟩ eq
  by_cases after : i<u
  · exact miss ⟨u,by omega,by omega,eq⟩
  have lt : v<j := by
    by_cases le : j≤v
    · exact False.elim (free ⟨u,v,z,by omega,le⟩)
    omega
  have back := (g (v+1) (by omega)).2.1 u (h.returns hk z)
  exact miss ⟨v+1,by omega,by omega,back.trans eq⟩

theorem interval_sufficient (ha : Rainbow a 0 k) (hk : 2≤k)
    (h : Antichain k n Z) (depth : DepthBelow k Z) :
    ∃ w : Word α, FullRecord k n Z w := by
  obtain ⟨w,g⟩ := follows_exists ha (interval_reservations h depth) (n+1)
  refine ⟨shift 1 w,?_⟩
  intro i j len last
  refine ⟨fun hit bad => reserved_misses g last bad hit,?_⟩
  intro free x
  have seen : Occurs w (i+1) (j+1) x := by
    apply Classical.byContradiction
    intro miss
    have diff (s t : Nat) (lo : i<s) (lt : s<t) (hi : t≤i+k) : w s ≠ w t := by
      intro eq
      have available := uncovered_free h hk g last free miss (by omega : i<t) (by omega)
      obtain ⟨p,l,r,e⟩ := (g t (by omega)).2.2 s lt (by omega) eq x available
      exact miss ⟨p,by omega,by omega,e⟩
    have distinct : DistinctAt k (i+1) w := by
      intro s t sl sh tl th e
      by_cases lt : s<t
      · exact False.elim (diff s t (by omega) lt (by omega) e)
      by_cases gt : t<s
      · exact False.elim (diff t s (by omega) gt (by omega) e.symm)
      omega
    obtain ⟨p,l,r,e⟩ := (distinct_hit ha distinct).1 x
    exact miss ⟨p,l,by omega,e⟩
  obtain ⟨p,l,r,e⟩ := seen
  exact ⟨p-1,by omega,by omega,by simpa [shift,show 1+(p-1)=p by omega] using e⟩

#print axioms Antichain.right
#print axioms Antichain.left
#print axioms Occupied.before
#print axioms release_end
#print axioms Antichain.returns
#print axioms interval_reservations
#print axioms reserved_misses
#print axioms uncovered_free
#print axioms interval_sufficient
end RainbowWindow
