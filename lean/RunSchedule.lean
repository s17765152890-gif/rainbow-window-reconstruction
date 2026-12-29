import Reservations
import RunObstruction

namespace RainbowWindow
variable {α : Type} {S : Nat → Prop} {k m d : Nat} {a : Word α}

abbrev FreeAt (m d : Nat) (S : Nat → Prop) (w : Word α) := FreeSlot (Held m d S) w
abbrev Scheduled (m d : Nat) (S : Nat → Prop) (w : Word α) := Follows m (Held m d S) w

theorem run_reservations (sp : SparseRuns k m d S) : Reservations k m (Held m d S) := by
  refine ⟨fun h => Held.before h,fun h => Held.between h,?_,?_,held_list m d S,sp⟩
  · intro p u v hu hv
    exact Release.unique (m:=m) (d:=d) (S:=S) (p:=p) hu hv
  · intro p u h
    obtain ⟨j,r,e⟩ := Release.last (m:=m) (d:=d) (S:=S) (p:=p) (a:=u) h
    have := r.1
    omega

theorem scheduled_exists (ha : Rainbow a 0 k) (sp : SparseRuns k m d S) (n : Nat) :
    ∃ w : Word α, Scheduled m d S w n :=
  follows_exists ha (run_reservations sp) n

#print axioms run_reservations
#print axioms scheduled_exists
end RainbowWindow
