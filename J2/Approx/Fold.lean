module

public import J2.Approx.TwoPoint
public import J2.Approx.WeightedLift

/-! # Polynomial lifting for negative first coefficients in the full degree chart -/

@[expose] public section
noncomputable section
namespace J2.Approx
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V : Plane K} {z : K} {r s c k e n m : ℕ}

theorem fold_starts (hp : border P = X^(4*e)*(X+C z)^e) (hz : z ≠ 0) :
    Starts (center (-z) P) e := by
  classical
  have hn := mul_ne_zero (pow_ne_zero (4*e) (X_ne_zero (R := K))) (pow_ne_zero e (X_add_C_ne_zero z))
  apply row_center_starts (hp.trans_ne hn)
  rw [hp,rootMultiplicity_mul hn,rootMultiplicity_eq_zero (by simp [IsRoot,hz]),
    show (X+C z) = X-C (-z) by simp,order_pow (X_sub_C_ne_zero _),rootMultiplicity_X_sub_C]
  simp

theorem fold_border (hp : border P = X^(4*e)*(X+C z)^e) (hm : m = 4*n+4) :
    border (y K^(4*e)*P^n) = (X^m*(X+C z)^n)^e := by
  rw [map_mul,map_pow,border_y,map_pow,hp,mul_pow,mul_pow,← mul_assoc,
    ← pow_mul,← pow_add,← pow_mul,← pow_mul,← pow_mul,hm,mul_comm e n,
    show 4*e+4*e*n = (4*n+4)*e by ring]

variable [CharZero K] [IsAlgClosed K]

/-- At the heavy point the factor supplies four extra powers after extraction.
At the other point it is a unit throughout the entire shift path. -/
theorem fold_bounded {L q : ℕ} {γ : ℤ} (hγ : 0 ≤ γ) (he : 1 < e) (hz : z ≠ 0) (hn : 0 < n) (hm : m = 4*n+4)
    (hp : border P = X^(4*e)*(X+C z)^e)
    (hl : Level (dir 1 γ) P (5*e)) (hb : Bound (inward 6 5) P (-((6:ℤ)*↑(4*e:ℕ))))
    (path : Shifts r s c k (center (-z) P) Q U V) (hs : Starts U e)
    (hu : Bound (inward L e) U (-((L:ℤ)*e)))
    (hq : 6*m ≤ 5*q) (ht : 5*(q-1) ≤ 6*m) (hd : e*(q-1) < L*(n+1)) :
    ∃ S, border S = X^m*(X+C z)^n ∧ Level (dir 1 γ) S (m+n) ∧
      Bound (inward 6 5) S (-((6:ℤ)*m)) ∧ x K^q ∣ y K^(4*e)*P^n-S^e := by
  have h₀ := fold_border hp hm
  have h₁ : Starts (y K^(4*e)*P^n) (e*m) := by
    apply origin_start (j := n*e) _ hz
    rw [h₀,mul_pow,← pow_mul,← pow_mul,mul_comm e m]
  have h₂ : Bound (inward 6 5) (y K^(4*e)*P^n) (-((6:ℤ)*↑(e*m:ℕ))) := by
    convert ((bound_y _ _).pow (4*e)).mul (hb.pow n) using 1
    rw [inward_one,hm]; push_cast; ring
  have h₃ : Level (dir 1 γ) (y K^(4*e)*P^n) (e*(m+n)) := by
    unfold Level at *
    convert ((bound_y _ _).pow (4*e)).mul (hl.pow n) using 1
    rw [hm]; push_cast; ring
  have hx := pow_ne_zero m (X_ne_zero (R := K))
  have hy := pow_ne_zero n (X_add_C_ne_zero z)
  have hdeg : (X^m*(X+C z)^n).natDegree = m+n := by
    rw [natDegree_mul hx hy,natDegree_X_pow,natDegree_pow,natDegree_X_add_C,mul_one]
  have test : ∀ {j : ℕ} {g : Polynomial K}, j < q → PowerRow e (y K^(4*e)*P^n) j g →
      (X^m*(X+C z)^n)^(e-1) ∣ g := by
    intro j g hj hr
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm m,mul_comm n]
    refine two_divisors hz ?_ (hr.unit_order_before path (by simp [hz]) he hn hs hu
      ((Nat.mul_le_mul_left e (by omega : j ≤ q-1)).trans_lt hd))
    rcases hr.initial_order (a := 6) (b := 5) he (by omega) h₁ h₂ (by decide) with h|h
    · exact h
    rw [Nat.sub_mul,one_mul]
    omega
  obtain ⟨S,hS,hl',hd'⟩ := lift_bounded he (mul_ne_zero hx hy) hdeg h₀ hγ h₃ test
  exact ⟨S,hS,hl',(origin_start hS hz).power_bound (a := 6) (b := 5) h₁
    (by omega) he h₂ hd' (by omega) (by omega),hd'⟩

theorem fold (he : 1 < e) (hz : z ≠ 0) (hn : 0 < n) (hn' : n ≤ 4) (hm : m = 4*n+4)
    (hp : border P = X^(4*e)*(X+C z)^e)
    (hl : Level (dir 1 1) P (5*e)) (hb : Bound (inward 6 5) P (-((6:ℤ)*↑(4*e:ℕ))))
    (path : Shifts r s c k (center (-z) P) Q U V) (hs : Starts U e)
    (hu : Bound (inward (5*e) e) U (-(5*(e:ℤ)*e))) :
    ∃ S, border S = X^m*(X+C z)^n ∧ Level (dir 1 1) S (m+n) ∧
      Bound (inward 6 5) S (-((6:ℤ)*m)) ∧ x K^(5*n+5) ∣ y K^(4*e)*P^n-S^e := by
  apply fold_bounded (L := 5*e) (by decide) he hz hn hm hp hl hb path hs
  · push_cast
    exact hu
  · omega
  · omega
  · rw [mul_comm 5 e,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

end J2.Approx
