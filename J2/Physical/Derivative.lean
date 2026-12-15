module

public import J2.Physical.Lift
public import J2.GD.Flux.Derivative

/-! # Differentiating the inverse coordinate at fixed orbit parameter -/

@[expose] public section
noncomputable section
namespace J2.Physical
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q R A B T U V W : Plane K}
    {f g : Polynomial K} {a b d z J : K} {m n r k i j : ℕ}

open MvPolynomial

def rate (d : K) := 2*y K-MvPolynomial.C d*x K

def flow (d : K) (P : Plane K) :=
  rate d*(x K*pderiv 0 P)+y K^2*pderiv 1 P

theorem flow_sum {ι : Type*} (d : K) (s : Finset ι) (T : ι → Plane K) :
    flow d (∑ i ∈ s, T i) = ∑ i ∈ s, flow d (T i) := by
  simp only [flow,map_sum,Finset.mul_sum,Finset.sum_add_distrib]

theorem flow_mul (d : K) (P Q : Plane K) :
    flow d (P*Q) = flow d P*Q + P*flow d Q := by
  rw [flow,flow,flow,pderiv_mul,pderiv_mul]
  ring

theorem flow_nat (d : K) (n : ℕ) (P : Plane K) :
    flow d (n*P) = n*flow d P := by
  rw [flow_mul,show flow d (n:Plane K) = 0 by
    rw [flow,← map_natCast (MvPolynomial.C : K →+* Plane K),pderiv_C,pderiv_C]; ring]
  ring

theorem flow_power (he : flow d P = Q*P) (m : ℕ) :
    flow d (P^m) = m*Q*P^m := by
  induction m with
  | zero => simp [flow]
  | succ i ih =>
    rw [pow_succ,flow_mul,ih,he]
    push_cast; ring

theorem flow_pair (d : K) : flow d (pair d) = rate d*pair d := by
  simp [flow,pair,rate,x,y]
  ring

theorem flow_x (d : K) : flow d (x K) = rate d*x K := by
  simp [flow,x]

theorem flow_y (d : K) : flow d (y K) = y K*y K := by
  simp [flow,y,sq]

theorem flow_lift (m : ℕ) (d : K) (f : K[X]) :
    flow d (lift m d f) = m*rate d*lift m d f := by
  rw [lift,flow_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hc (a : K) : flow d (MvPolynomial.C a) = 0 := by simp [flow]
  rw [flow_mul,flow_mul,hc,flow_power (flow_pair d),flow_power (flow_x d),
    Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  ring

def moment (r k : ℕ) (T : ℕ → Plane K) :=
  ∑ i ∈ Finset.range (r+1), ((r-i).choose k:Plane K) * (y K^i*T i)

theorem choose (hi : i ≤ r) (k : ℕ) :
    ((r-i).choose (k+1):Plane K)*(k+1) = ((r-i).choose k:Plane K)*((r:Plane K)-i-k) := by
  by_cases hk : k ≤ r-i
  · have h := congrArg (Nat.cast : ℕ → Plane K) (Nat.choose_succ_right_eq (r-i) k)
    rwa [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk,Nat.cast_sub hi,Nat.cast_add,Nat.cast_one] at h
  simp [Nat.choose_eq_zero_of_lt (show r-i < k by omega),Nat.choose_eq_zero_of_lt
    (show r-i < k+1 by omega)]

theorem flow_moment {T : ℕ → Plane K} (ht : ∀ i, flow d (T i) = m*rate d*T i)
    (r k : ℕ) :
    flow d (moment r k T) = ((m:Plane K)*rate d+((r:Plane K)-k)*y K)*moment r k T -
      ((k:Plane K)+1)*y K*moment r (k+1) T := by
  simp only [moment,flow_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [flow_nat,flow_mul,flow_power (flow_y d),ht]
  linear_combination y K*y K^i*T i*choose (K := K) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) k

end J2.Physical
