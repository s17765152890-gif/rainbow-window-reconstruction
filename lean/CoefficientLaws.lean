import EndpointCount
import Avoidance

namespace RainbowWindow
variable {α : Type} {a : Word α} {k d : Nat}

/-- Coefficient of z^(i+1) in 1-P_k. Truncated subtraction makes all
coefficients at and after degree k equal to zero. -/
def weight (k i : Nat) := (k-(i+1))*fact i

def total (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

theorem total_congr {n : Nat} {f g : Nat → Nat} (eq : ∀ i, i<n → f i=g i) :
    total n f = total n g :=
  congrArg List.sum (List.map_congr_left (fun i hi => eq i (List.mem_range.mp hi)))

theorem total_succ (n : Nat) (f : Nat → Nat) : total (n+1) f = total n f + f n := by
  unfold total
  rw [List.range_succ,List.map_append,List.map_singleton,sum_snoc_nat]

theorem total_head (n : Nat) (f : Nat → Nat) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  unfold total
  rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
  rfl

theorem total_rev (n : Nat) (f : Nat → Nat) :
    total n (fun i => f (n-1-i)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_head,total_succ]
    have e : total n (fun i => f (n+1-1-(i+1))) = total n (fun i => f (n-1-i)) :=
      total_congr (fun i hi => congrArg f (by omega))
    rw [e,ih,show n+1-1-0=n by omega,Nat.add_comm]

theorem total_truncate {m n : Nat} (le : m ≤ n) (f : Nat → Nat)
    (zero : ∀ i, m ≤ i → f i = 0) : total n f = total m f := by
  induction n with
  | zero => rw [show m=0 by omega]
  | succ n ih =>
    by_cases e : m=n+1
    · rw [e]
    rw [total_succ,zero n (by omega),Nat.add_zero,ih (by omega)]

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total_succ,total_succ n f,total_succ n g,ih]; omega

theorem total_scale (n b : Nat) (f : Nat → Nat) :
    total n (fun i => b * f i) = b * total n f :=
  sum_mul_left f _ _

theorem weight_zero {i : Nat} (h : k ≤ i+1) : weight k i = 0 := by
  simp [weight,Nat.sub_eq_zero_of_le h]

/-- The coefficient identity (1-kz)A=P_k in subtraction-free form. -/
theorem allCount_step (ha : Rainbow a 0 k) (n : Nat) :
    allCount a k (n+1) + weight k n = k * allCount a k n := by
  by_cases h : n+1 ≤ k
  · rw [allCount_short ha h,allCount_short ha (by omega : n≤k),
      weight,fact,← Nat.add_mul,show n+1+(k-(n+1))=k by omega]
  · rw [allCount_long ha (by omega : k≤n+1),allCount_long ha (by omega : k≤n),
      weight_zero (by omega),Nat.add_zero,show n+1-k=n-k+1 by omega,Nat.pow_succ]
    rw [← Nat.mul_assoc,Nat.mul_comm _ k]

theorem allCount_convolution (ha : Rainbow a 0 k) (n : Nat) :
    allCount a k (n+1) = total (n+1)
      (fun i => returnCount a k (i+1) * allCount a k (n-i)) := by
  have h := first_return_convolution ha (by omega : 0<n+1)
  simp only [Nat.add_sub_add_right] at h
  exact h

theorem returnCount_one (ha : Rainbow a 0 k) (hk : 1 ≤ k) : returnCount a k 1 = 1 := by
  have h := allCount_convolution ha 0
  simpa [total,allCount_short ha hk,allCount_zero ha,fact] using h.symm

/-- For n+1 at least two, this is [z^(n+1)] P_k F_k = -weight k n.
All quantities in the equality are naturals. -/
theorem returnCount_coeff (ha : Rainbow a 0 k) (n : Nat) :
    returnCount a k (n+2) + weight k (n+1) =
      total (n+1) (fun j => weight k j * returnCount a k (n+1-j)) := by
  let F := returnCount a k
  let A := allCount a k
  let f (i : Nat) := F (i+1) * A (n+1-i)
  let g (i : Nat) := F (i+1) * weight k (n-i)
  have scale : total (n+1) f + total (n+1) g = k * A (n+1) := by
    rw [← total_add]
    have old : A (n+1) = total (n+1) (fun i => F (i+1) * A (n-i)) :=
      allCount_convolution ha n
    rw [old,← total_scale]
    apply total_congr
    intro i hi
    dsimp only [f,g,F,A]
    rw [← Nat.mul_add,show n+1-i=n-i+1 by omega,allCount_step ha]
    rw [← Nat.mul_assoc,Nat.mul_comm (returnCount a k (i+1)) k,Nat.mul_assoc]
  have next : A (n+2) = total (n+1) f + F (n+2) := by
    have h := allCount_convolution ha (n+1)
    rw [total_succ,Nat.sub_self,allCount_zero ha,Nat.mul_one] at h
    exact h
  have step : A (n+2) + weight k (n+1) = k * A (n+1) := allCount_step ha (n+1)
  have e : total (n+1) (fun j => weight k j * returnCount a k (n+1-j)) = total (n+1) g := by
    rw [← total_rev (n+1) (fun j => weight k j * returnCount a k (n+1-j))]
    apply total_congr
    intro i hi
    simp only [g,F,show n+1-1-i=n-i by omega,show n+1-(n-i)=i+1 by omega,Nat.mul_comm]
  rw [e]
  change F (n+2) + weight k (n+1) = total (n+1) g
  omega

/-- Fixed width k-1, starting exactly at d=k. -/
theorem returnCount_width (ha : Rainbow a 0 k) (hk : 2 ≤ k) (hd : k ≤ d) :
    returnCount a k d =
      total (k-1) (fun i => weight k i * returnCount a k (d-(i+1))) := by
  obtain ⟨n,rfl⟩ : ∃ n, d=n+2 := ⟨d-2,by omega⟩
  have h := returnCount_coeff ha n
  rw [weight_zero hd,Nat.add_zero] at h
  rw [h,total_truncate (by omega : k-1 ≤ n+1) _
    (fun i hi => by rw [weight_zero (by omega : k ≤ i+1),Nat.zero_mul])]
  apply total_congr
  intro i _
  rw [show n+2-(i+1)=n+1-i by omega]

/-- All positive coefficients of P_k B_k vanish. -/
theorem tailCount_coeff (ha : Rainbow a 0 k) (hk : 2 ≤ k) (n : Nat) :
    tailCount a k (n+1) = total (n+1) (fun i => weight k i * tailCount a k (n-i)) := by
  induction n with
  | zero =>
    have h := tailCount_step ha 0
    simp only [tailCount_zero ha,returnCount_one ha (by omega),Nat.mul_one,Nat.zero_add] at h
    rw [total_succ]
    simp [total,weight,fact,tailCount_zero ha,List.range_zero]
    omega
  | succ n ih =>
    let B := tailCount a k
    let F := returnCount a k
    let b (i : Nat) := weight k i * B (n+1-i)
    let f (i : Nat) := weight k i * F (n+1-i)
    have scale : total (n+1) b + total (n+1) f = k * B (n+1) := by
      rw [← total_add]
      change _ = k * tailCount a k (n+1)
      rw [ih,← total_scale]
      apply total_congr
      intro i hi
      dsimp only [b,f,B,F]
      rw [← Nat.mul_add,show n+1-i=n-i+1 by omega,← tailCount_step ha]
      rw [← Nat.mul_assoc,Nat.mul_comm (weight k i) k,Nat.mul_assoc]
    have ret : F (n+2) + weight k (n+1) = total (n+1) f := returnCount_coeff ha n
    have step : k * B (n+1) = B (n+2) + F (n+2) := tailCount_step ha (n+1)
    rw [total_succ,Nat.sub_self,tailCount_zero ha,Nat.mul_one]
    change B (n+2) = total (n+1) b + weight k (n+1)
    omega

#print axioms total_congr
#print axioms total_succ
#print axioms total_head
#print axioms total_rev
#print axioms total_truncate
#print axioms total_add
#print axioms total_scale
#print axioms weight_zero
#print axioms allCount_step
#print axioms allCount_convolution
#print axioms returnCount_one
#print axioms returnCount_coeff
#print axioms returnCount_width
#print axioms tailCount_coeff
end RainbowWindow
