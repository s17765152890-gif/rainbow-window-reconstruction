import ArcInverse
import PartitionSum

namespace RainbowWindow
variable {α : Type} {n k : Nat} {a w v : Word α} {Z : Diagram}

def ArcImage (α : Type) (n : Nat) (D : Diagram) : Diagram :=
  fun i j => ∃ w : Word α, diagram n w=D ∧ Arc n w i j

theorem arc_image (n : Nat) (w : Word α) :
    ArcImage α n (diagram n w)=Arc n w := by
  funext i j
  apply propext
  constructor
  · rintro ⟨v,eq,e⟩
    exact e.map (renamed_iff_diagram.mpr eq)
  exact fun e => ⟨w,rfl,e⟩

theorem arc_orbit (n : Nat) (w v : Word α) :
    Arc n w=Arc n v ↔ diagram n w=diagram n v := by
  constructor
  · intro eq
    apply renamed_iff_diagram.mp
    exact renamed_iff_internal_arcs.mpr (by intro i j _; rw [eq])
  intro eq
  rw [← arc_image,eq,arc_image]

/-- Counting reduced graphs counts exact word classes once each.
All intervals are tested and the whole interval is positive. -/
theorem counts_arc_graphs (ha : Rainbow a 0 k) (h : Antichain 0 n Z) :
    Counts (fun E => ArcGraph n k E ∧ ArcCover Z E)
      (orbitCount n (fun w : Word α => OntoInterval w 0 n ∧ FullRecord 0 n Z w)) := by
  apply (counts_orbits ha n _).transport (ArcImage α n)
  · rintro _ ⟨w,⟨hit,recd⟩,rfl⟩
    rw [arc_image]
    exact (arc_inverse ha h).mp ⟨w,hit,recd,rfl⟩
  · rintro _ _ ⟨w,_,rfl⟩ ⟨v,_,rfl⟩ eq
    rw [arc_image,arc_image] at eq
    exact (arc_orbit _ _ _).mp eq
  intro E g
  obtain ⟨w,hit,recd,rfl⟩ := (arc_inverse ha h).mpr g
  exact ⟨_,⟨w,⟨hit,recd⟩,rfl⟩,arc_image n w⟩

/-- If the whole interval fails, all its subintervals fail too. -/
theorem every_interval_fails :
    (∀ i j, i≤j → j≤n → ¬ OntoInterval w i j) ↔ ¬ OntoInterval w 0 n := by
  refine ⟨fun h => h 0 n (by omega) (by omega),?_⟩
  intro no i j _ hi yes
  apply no
  intro x
  obtain ⟨p,_,r,e⟩ := yes x
  exact ⟨p,by omega,by omega,e⟩

/-- On k+1 letters the all-negative complete record counts partitions
into at most k blocks, including the empty partition if n=0. -/
theorem counts_all_failed (ha : Rainbow a 0 (k+1)) (n : Nat) :
    Counts (Orbits n (fun w : Word α => ¬ OntoInterval w 0 n))
      (total (k+1) (stirling n)) := by
  apply (counts_bounded_growth k n).transport (diagram n)
  · rintro u ⟨q,le,g⟩
    have hu : Unique a 0 q :=
      fun i j l r s t e => ha.2 i j l (by omega) s (by omega) e
    refine ⟨fun i => a (u i),?_,(diagram_of_labels hu g (fun _ _ => rfl)).symm⟩
    intro onto
    obtain ⟨i,_,hi,e⟩ := onto (a k)
    have lt := g.lt hi
    have := ha.2 (u i) k (by omega) (by omega) (by omega) (by omega) e
    omega
  · rintro u v ⟨_,_,g⟩ ⟨_,_,h⟩ eq
    exact (g.canonical h eq).2
  rintro _ ⟨w,no,rfl⟩
  obtain ⟨x,miss⟩ := Classical.not_forall.mp no
  obtain ⟨q,u,f,g,un,label⟩ := growth_of_word w n
  have absent : x ∉ letters f q := by
    intro mem
    obtain ⟨j,_,lt,e⟩ := (letters_mem _ _ _).mp mem
    obtain ⟨i,_,hi,eq⟩ := (g.used j).mpr lt
    exact miss ⟨i,by omega,hi,by rw [label _ hi,eq,e]⟩
  obtain ⟨ys,_,all,len⟩ := frame_counts ha
  have nd := List.nodup_cons.mpr ⟨absent,letters_nodup un (Nat.le_refl _)⟩
  have le := nodup_le_of_subset nd (ys:=ys) (fun {x} _ => (all x).mpr trivial)
  simp only [letters,List.length_cons,List.length_map,List.length_range,len] at le
  exact ⟨u,⟨q,by omega,g⟩,diagram_of_labels un g label⟩

#print axioms arc_image
#print axioms arc_orbit
#print axioms counts_arc_graphs
#print axioms every_interval_fails
#print axioms counts_all_failed
end RainbowWindow
