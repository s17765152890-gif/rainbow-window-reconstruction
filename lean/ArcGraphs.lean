import ArcRecords

namespace RainbowWindow
variable {α β : Type} {n k i j : Nat} {a w : Word α} {E Z : Diagram}

/-- Compressed boundary arcs. There is one arc at each real head and
each real tail. There are k roots. A boundary-to-boundary arc is forbidden
because the whole word is assumed to contain every letter. -/
structure ArcGraph (n k : Nat) (E : Diagram) : Prop where
  bounds : ∀ {i j}, E i j → i≤j ∧ j≤n
  full : ¬ E 0 n
  head : ∀ j, j<n → ∃ i, E i j
  incoming : ∀ {i s j}, E i j → E s j → j<n → i=s
  tail : ∀ i, 0<i → i≤n → ∃ j, E i j
  outgoing : ∀ {i j t}, E i j → E i t → 0<i → j=t
  roots : Counts (E 0) k

theorem arc_head (w : Word α) (lt : j<n) : ∃ i, Arc n w i j := by
  let Q (i : Nat) := i≤j ∧ ¬ Occurs w i j (w j)
  obtain ⟨i,⟨le,no⟩,mn⟩ := least_witness Q j ⟨by omega,by rintro ⟨t,l,r,_⟩; omega⟩
  refine ⟨i,le,by omega,w j,no,?_,fun _ => rfl⟩
  intro pos
  have occ : Occurs w (i-1) j (w j) :=
    Classical.byContradiction (fun miss => mn (i-1) (by omega) ⟨by omega,miss⟩)
  obtain ⟨t,l,r,eq⟩ := occ
  have : ¬ i≤t := fun h => no ⟨t,h,r,eq⟩
  rwa [show i-1=t by omega]

theorem arc_tail (w : Word α) (last : i≤n) : ∃ j, Arc n w i j := by
  let Q (t : Nat) := i≤t ∧ t≤n ∧ (t<n → w t=w (i-1))
  obtain ⟨j,⟨a,b,eq⟩,mn⟩ := least_witness Q n ⟨last,by omega,by omega⟩
  refine ⟨j,a,b,w (i-1),?_,fun _ => rfl,eq⟩
  rintro ⟨t,l,r,e⟩
  exact mn t r ⟨l,by omega,fun _ => e⟩

theorem root_labels (hit : OntoInterval w 0 n) :
    (∀ j t, Arc n w 0 j → Arc n w 0 t → w j=w t → j=t) ∧
    ∀ x, ∃ j, Arc n w 0 j ∧ w j=x := by
  have lt (j : Nat) (e : Arc n w 0 j) : j<n := by
    have ne : j≠n := by intro h; subst j; exact e.missing hit
    have := e.2.1
    omega
  constructor
  · intro j t hj ht eq
    have jn := lt j hj
    have tn := lt t ht
    obtain ⟨_,_,x,no,_,rx⟩ := hj
    obtain ⟨_,_,y,ny,_,ry⟩ := ht
    by_cases g : j<t
    · exact False.elim (ny ⟨j,by omega,g,eq.trans (ry tn)⟩)
    by_cases h : t<j
    · exact False.elim (no ⟨t,by omega,h,eq.symm.trans (rx jn)⟩)
    omega
  intro x
  obtain ⟨p,_,l,eq⟩ := hit x
  obtain ⟨j,e,mn⟩ := least_witness (fun t => w t=x) p eq
  have le : j≤p := by
    by_cases h : p<j
    · exact False.elim (mn p h eq)
    omega
  exact ⟨j,⟨by omega,by omega,x,by rintro ⟨t,_,h,f⟩; exact mn t h f,
    by omega,fun _ => e⟩,e⟩

theorem arc_graph (ha : Rainbow a 0 k) (hit : OntoInterval w 0 n) :
    ArcGraph n k (Arc n w) := by
  refine ⟨fun e => ⟨e.1,e.2.1⟩,fun e => e.missing hit,
      fun _ h => arc_head w h,fun e f h => e.incoming f h,
      fun _ _ l => arc_tail w l,fun e f h => e.outgoing f h,?_⟩
  have all : Counts (fun j => j<n+1) (n+1) :=
    ⟨List.range (n+1),List.nodup_range,fun _ => List.mem_range,List.length_range⟩
  have sub : ∀ j, Arc n w 0 j → j<n+1 := by
    intro j e; have := e.2.1; omega
  have h := all.restrict sub
  obtain ⟨inj,surj⟩ := root_labels hit
  have c := h.transport (R:=fun _ => True) w (fun _ _ => trivial) inj (fun x _ => surj x)
  exact c.unique (frame_counts ha) ▸ h

/-- Match two duplicate-free lists in their given order. -/
theorem pair_lists (b : β) (xs : List α) (ys : List β)
    (dx : xs.Nodup) (dy : ys.Nodup) (eq : xs.length=ys.length) :
    ∃ f : α → β, (∀ x, x∈xs → f x∈ys) ∧
      (∀ x y, x∈xs → y∈xs → f x=f y → x=y) ∧
      (∀ y, y∈ys → ∃ x, x∈xs ∧ f x=y) := by
  classical
  induction xs generalizing ys with
  | nil =>
    have : ys=[] := by simpa using eq.symm
    subst ys
    exact ⟨fun _ => b,by simp⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      obtain ⟨nx,ndx⟩ := List.nodup_cons.mp dx
      obtain ⟨ny,ndy⟩ := List.nodup_cons.mp dy
      obtain ⟨f,into,inj,onto⟩ := ih ys ndx ndy (by simpa using eq)
      let g : α → β := fun u => if u=x then y else f u
      have ge : g x=y := by simp [g]
      have gf (u : α) (h : u∈xs) : g u=f u := by
        have ne : u≠x := fun e => nx (e ▸ h)
        simp [g,ne]
      refine ⟨g,?_,?_,?_⟩
      · intro u h
        rcases List.mem_cons.mp h with e|m
        · subst u; exact List.mem_cons.mpr (.inl ge)
        rw [gf u m]
        exact List.mem_cons.mpr (.inr (into _ m))
      · intro u v hu hv e
        rcases List.mem_cons.mp hu with eu|mu <;> rcases List.mem_cons.mp hv with ev|mv
        · exact eu.trans ev.symm
        · subst u
          rw [ge,gf v mv] at e
          exact False.elim (ny (e.symm ▸ into _ mv))
        · subst v
          rw [ge,gf u mu] at e
          exact False.elim (ny (e ▸ into _ mu))
        rw [gf u mu,gf v mv] at e
        exact inj u v mu mv e
      intro z hz
      rcases List.mem_cons.mp hz with ez|mz
      · exact ⟨x,by simp,ge.trans ez.symm⟩
      obtain ⟨u,m,e⟩ := onto z mz
      exact ⟨u,List.mem_cons.mpr (.inr m),(gf u m).trans e⟩

theorem ArcGraph.root_bijection (h : ArcGraph n k E) (ha : Rainbow a 0 k) :
    ∃ f : Word α, (∀ j t, E 0 j → E 0 t → f j=f t → j=t) ∧
      ∀ x, ∃ j, E 0 j ∧ f j=x := by
  obtain ⟨xs,dx,hx,len⟩ := h.roots
  obtain ⟨ys,dy,hy,ly⟩ := frame_counts ha
  obtain ⟨f,_,inj,surj⟩ := pair_lists (a 0) xs ys dx dy (len.trans ly.symm)
  refine ⟨f,fun j t e g => inj j t ((hx j).mpr e) ((hx t).mpr g),?_⟩
  intro x
  obtain ⟨j,mem,eq⟩ := surj x ((hy x).mpr trivial)
  exact ⟨j,(hx j).mp mem,eq⟩

#print axioms arc_head
#print axioms arc_tail
#print axioms root_labels
#print axioms arc_graph
#print axioms pair_lists
#print axioms ArcGraph.root_bijection
end RainbowWindow
