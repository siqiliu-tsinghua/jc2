module

public import J2.Approx.Fold
public import J2.GD.Flux.Derivative
public import J2.Check.Local

/-! # Euler equations for the lifted polynomial roots -/

@[expose] public section
noncomputable section
namespace J2.Approx
open MvPolynomial Check

variable {K : Type*} [Field K] {P S : Plane K} {d e n q : ℕ}

def total (P : Plane K) := x K*pderiv 0 P + y K*pderiv 1 P

theorem total_power (P : Plane K) (n : ℕ) :
    P*total (P^n) = n*P^n*total P := by
  unfold total
  linear_combination x K*scaled_diff_pow P 0 n + y K*scaled_diff_pow P 1 n

theorem total_factor (P : Plane K) (d n : ℕ) :
    P*total (y K^d*P^n) = y K^d*P^n*(d*P+n*total P) := by
  have hh := total_power P n
  unfold total at *
  rw [pderiv_mul,pderiv_mul,pderiv_pow (f := y K) (i := 0),
    pderiv_X_of_ne (by decide : (1:Fin 2) ≠ 0),mul_zero,zero_mul,zero_add]
  have ht := scaled_diff_pow (y K) 1 d
  rw [pderiv_X_self,mul_one] at ht
  linear_combination y K^d*hh + P*P^n*ht

def moment (e d n : ℕ) (S P : Plane K) :=
  (e:Plane K)*total S*P-S*((d:Plane K)*P+n*total P)

/-- The Euler logarithmic derivative retains all rows of the congruence. -/
theorem log_fold (hp : border P ≠ 0) (h : x K^q ∣ y K^d*P^n-S^e) :
    x K^q ∣ moment e d n S P := by
  have ha : x K^q ∣ total (y K^d*P^n)-total (S^e) := by
    have hl := (GD.x_dvd_euler h).add ((GD.x_dvd_dy h).mul_left (y K))
    simpa only [map_sub,mul_sub,sub_add_sub_comm,total] using hl
  apply x_pow_cancel (show border (y K^d*P^n) ≠ 0 by
    rw [map_mul,map_pow,border_y,map_pow]; exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (pow_ne_zero _ hp))
  convert (h.mul_left ((e:Plane K)*total S*P)).sub (ha.mul_left (S*P)) using 1
  unfold moment
  linear_combination S*total_factor P d n - P*total_power S e

theorem total_coeff (P : Plane K) (i j : ℕ) :
    entry (total P) i j = (i+(j:K))*entry P i j := by
  rw [total,entry_add,entry_euler P i j 0,entry_euler P i j 1,idx_left,idx_right,add_mul]

theorem moment_coeff (e d n : ℕ) (S P : Plane K) (i j : ℕ) :
    entry (moment e d n S P) i j =
    ∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.range (j+1),
      ((e:K)*(a+(b:K))-(d+n*((↑(i-a:ℕ):K)+↑(j-b:ℕ)))) *
        entry S a b * entry P (i-a) (j-b) := by
  rw [moment,entry_sub,entry_mul,entry_mul]
  simp only [entry_add,← map_natCast (C : K →+* Plane K),
    entry_scale,total_coeff,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end J2.Approx
