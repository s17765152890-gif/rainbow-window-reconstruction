import StirlingGrowth
import CoefficientLaws

namespace RainbowWindow
variable {α : Type} {a : Word α} {k n q d : Nat} {u : Word Nat}

theorem counts_bounded_growth (k n : Nat) :
    Counts (fun u => ∃ q, q≤k ∧ Growth n q u) (total (k+1) (stirling n)) := by
  have sum := counts_sum (List.range (k+1)) List.nodup_range (Growth n)
    (stirling n) (fun q _ => counts_growth n q)
    (fun _ _ _ _ _ h g => (h.canonical g rfl).1)
  apply sum.congr
  intro u
  simp [List.mem_range,Nat.lt_succ_iff]

theorem growth_labels (ha : Rainbow a 0 k) (hq : q≤k) (h : Growth n q u) :
    Partitions α n (diagram n u) := by
  have hu : Unique a 0 q := fun i j l r s t e =>
    ha.2 i j l (by omega) s (by omega) e
  exact ⟨fun i => a (u i),trivial,(diagram_of_labels hu h (fun _ _ => rfl)).symm⟩

/-- Number of position partitions represented by words over k letters. -/
theorem partition_stirling (ha : Rainbow a 0 k) (n : Nat) :
    partitionCount α n = total (k+1) (stirling n) := by
  apply (counts_partitions ha n).unique
  apply (counts_bounded_growth k n).transport (diagram n)
  · rintro u ⟨q,hq,h⟩
    exact growth_labels ha hq h
  · rintro u v ⟨q,_,h⟩ ⟨p,_,g⟩ same
    exact (h.canonical g same).2
  · rintro _ ⟨w,_,rfl⟩
    obtain ⟨q,u,hq,h,same⟩ := bounded_growth ha w n
    exact ⟨u,⟨q,hq,h⟩,same⟩

theorem partition_stirling_pos (ha : Rainbow a 0 k) (hn : 0<n) :
    partitionCount α n = total k (fun i => stirling n (i+1)) := by
  obtain ⟨t,rfl⟩ : ∃ t, n=t+1 := ⟨n-1,by omega⟩
  rw [partition_stirling ha,total_head,stirling,Nat.zero_add]

/-- The empty-fibre equation with the sum over all positive block counts
and no auxiliary partition cardinality left over. -/
theorem orbit_empty_stirling (ha : Rainbow a 0 k) (hk : 2≤k) (d : Nat) :
    Counts (Orbits (d+k) (Misses (α := α) k d))
      (total k (fun i => stirling (d+k) (i+1)) - hitClassSum a k d) := by
  rw [← partition_stirling_pos ha (by omega : 0<d+k)]
  exact orbit_empty ha d

#print axioms counts_bounded_growth
#print axioms growth_labels
#print axioms partition_stirling
#print axioms partition_stirling_pos
#print axioms orbit_empty_stirling
end RainbowWindow
