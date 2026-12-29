import SlotEnumeration

namespace RainbowWindow
variable {α : Type} {n h r : Nat} {Z : Diagram} {a w : Word α} {u v : Word Nat}

def leftSlots (h : Nat) (u : Word Nat) (i : Nat) := if i<h then 0 else u (i-h)
def rightSlots (n r : Nat) (v : Word Nat) (j : Nat) := if j<r then v j else n

theorem build_slots (h : Nat) (c : Antichain 0 n Z) (front : ∃ y, Z 0 y)
    (back : ∃ x, Z x n) (positive : ¬ Z 0 n)
    (l : IncreasingList r (FreeSource Z n) u) (g : IncreasingList r (FreeTarget Z n) v) :
    Slots n h r Z (leftSlots h u) (rightSlots n r v) := by
  have lp (i : Nat) (hi : i<r) : 0<u i := by
    obtain ⟨y,z⟩ := front
    have ne : u i≠0 := fun eq => (l.mem i hi).2 y (by rwa [eq])
    omega
  have rp (j : Nat) (hj : j<r) : v j<n := by
    obtain ⟨x,z⟩ := back
    have ne : v j≠n := fun eq => (g.mem j hj).2 x (by rwa [eq])
    have := (g.mem j hj).1
    omega
  refine ⟨c,front,back,positive,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j le hj
    unfold leftSlots
    split
    · exact Nat.zero_le _
    rw [if_neg (by omega : ¬ j<h)]
    exact l.mono (by omega) (by omega)
  · intro i j le hj
    unfold rightSlots
    split <;> split
    · exact g.mono le (by omega)
    · exact (g.mem _ (by omega)).1
    · omega
    exact Nat.le_refl _
  · intro i hi
    unfold leftSlots
    split
    · omega
    exact (l.mem _ (by omega)).1
  · intro j hj
    unfold rightSlots
    split
    · exact (g.mem _ (by omega)).1
    omega
  · intro i hi
    unfold leftSlots
    split
    · simp_all only [iff_true]
    have := lp (i-h) (by omega)
    omega
  · intro j hj
    unfold rightSlots
    split
    · have := rp j (by omega); omega
    omega
  · intro i hi pos
    unfold leftSlots at pos ⊢
    split at pos
    · omega
    rw [if_neg (by omega : ¬ i<h)]
    exact (l.mem _ (by omega)).2
  · intro j hj lt
    unfold rightSlots at lt ⊢
    split at lt
    · rw [if_pos (by omega : j<r)]
      exact (g.mem _ (by omega)).2
    omega
  · intro x _ fin miss
    obtain ⟨i,hi,eq⟩ := l.all x ⟨fin,miss⟩
    exact ⟨i+h,by omega,by simpa [leftSlots,show ¬ i+h<h by omega] using eq⟩
  · intro y lt miss
    obtain ⟨j,hj,eq⟩ := g.all y ⟨by omega,miss⟩
    exact ⟨j,by omega,by simpa [rightSlots,hj] using eq⟩
  · intro i j hi hj pos eq
    have low : ¬ i<h := fun e => by simp [leftSlots,e] at pos
    have low' : ¬ j<h := fun e => by rw [eq] at pos; simp [leftSlots,e] at pos
    simp only [leftSlots,low,low',if_false] at eq
    have := l.inj (i:=i-h) (j:=j-h) (by omega) (by omega) eq
    omega
  intro i j hi hj lt eq
  have low : i<r := by
    by_cases e : i<r
    · exact e
    simp [rightSlots,e] at lt
  have low' : j<r := by
    by_cases e : j<r
    · exact e
    rw [eq] at lt; simp [rightSlots,e] at lt
  exact g.inj low low' (by simpa only [rightSlots,low,low',if_true] using eq)

/-- All singleton tests fail on an alphabet of size at least two. Their
coverage by maximal failures supplies the two forced boundary arcs. -/
theorem slots_exist (h : Nat) (hn : 0<n) (c : Antichain 0 n Z)
    (single : ∀ i, i<n → InBad Z i (i+1)) (positive : ¬ Z 0 n) :
    ∃ r L R, Slots n h r Z L R := by
  obtain ⟨x,y,f,e,_⟩ := single 0 hn
  obtain ⟨b,d,g,_,a'⟩ := single (n-1) (by omega)
  have := (c.bounds g).2
  obtain ⟨r,u,v,l,t⟩ := free_lists c
  exact ⟨r,_,_,build_slots h c ⟨y,by rwa [show 0=x by omega]⟩
    ⟨b,by rwa [show n=d by omega]⟩ positive l t⟩

theorem slots_of_word (ha : Rainbow a 0 (h+1)) (hp : 0<h)
    (hit : OntoInterval w 0 n) :
    ∃ r L R, Slots n h r (MaximalBad 0 n w) L R := by
  have hn : 0<n := by
    obtain ⟨p,_,lt,_⟩ := hit (a 0)
    omega
  refine slots_exist h hn (maximal_antichain _ _ _) ?_ (fun z => z.2.2.1 hit)
  intro i lt
  apply Classical.byContradiction
  intro none
  have yes : Covers 1 i w := (maximal_record 0 n w i (i+1) (by omega) lt).mpr none
  have := covers_length ha yes
  omega

#print axioms build_slots
#print axioms slots_exist
#print axioms slots_of_word
end RainbowWindow
