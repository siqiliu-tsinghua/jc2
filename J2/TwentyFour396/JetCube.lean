module

public import J2.TwentyFour396.Rays

/-! # Recovering the first two contacts and a double zero of each residual -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {f g : K[X]} {i n : ℕ}

def Simple (f : K[X]) : Prop := ∃ u, f = X*u ∧ u.eval 0 ≠ 0

theorem light_dvd (hp : Bound light P (-24)) (hi : 3*i+8*(n-1) < 24) :
    X^n ∣ coeffX P i := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have ht := hp _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at ht
  omega

theorem cube_one (P : Plane K) :
    coeffX (P^3) 1 = 3*coeffX P 0^2*coeffX P 1 := by
  norm_num [pow_succ,coeffX_mul,Finset.sum_range_succ]
  ring

theorem cube_two (P : Plane K) :
    coeffX (P^3) 2 = 3*coeffX P 0^2*coeffX P 2+3*coeffX P 0*coeffX P 1^2 := by
  norm_num [pow_succ,coeffX_mul,Finset.sum_range_succ]
  ring

theorem cube_three (P : Plane K) :
    coeffX (P^3) 3 = 3*coeffX P 0^2*coeffX P 3+
      6*coeffX P 0*coeffX P 1*coeffX P 2+coeffX P 1^3 := by
  norm_num [pow_succ,coeffX_mul,Finset.sum_range_succ]
  ring

theorem Simple.dvd (h : Simple f) : X ∣ f := by
  obtain ⟨u,hu,_⟩ := h
  exact ⟨u,hu⟩

variable [CharZero K]

theorem Simple.reduce (h : Simple f) (hd : X^3 ∣ 3*f^2*g) : X ∣ g := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨p,hp⟩ := hd
  have he : 3*u^2*g = X*p := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := K)))
    linear_combination hp
  have hz := congrArg (eval 0) he
  simp only [eval_mul,eval_pow,eval_ofNat,eval_X,zero_mul] at hz
  rw [X_dvd_iff,coeff_zero_eq_eval_zero]
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hu))

theorem early_dvd (hp : Bound light P (-24)) (hs : Simple (border Q))
    (hd : x K^n ∣ P-Q^3) (hi : i < n) (hh : i < 3) : X ∣ coeffX Q i := by
  have ht (j : ℕ) (hj : j < n) (hk : j < 3) : X^3 ∣ coeffX (Q^3) j := by
    rw [← coeffX_eq hd hj]
    exact light_dvd hp (by omega)
  have hs' : Simple (coeffX Q 0) := by rwa [coeffX_zero]
  have h₁ (ha : 1 < n) : X ∣ coeffX Q 1 := by
    apply hs'.reduce
    rw [← cube_one]
    exact ht 1 ha (by decide)
  interval_cases i
  · exact hs'.dvd
  · exact h₁ hi
  · apply hs'.reduce
    have h₂ := ht 2 hi (by decide)
    rw [cube_two] at h₂
    apply (dvd_add_left ?_).mp h₂
    rw [show (X : K[X])^3 = X*X^2 by ring]
    exact mul_dvd_mul (dvd_mul_of_dvd_right hs'.dvd _) (pow_dvd_pow_of_dvd (h₁ (by omega)) _)

theorem cube_dvd (hp : Bound light P (-24)) (hs : Simple (border Q))
    (hd : x K^n ∣ P-Q^3) (hn : 0 < n) (hn' : n < 6) : X^2 ∣ coeffX (Q^3) n := by
  have ht (j k : ℕ) (hj : j < 3 ∧ j < n) (hk : k < 3 ∧ k < n) :
      X^2 ∣ coeffX Q j * coeffX Q k := by
    rw [sq]
    exact mul_dvd_mul (early_dvd hp hs hd hj.2 hj.1) (early_dvd hp hs hd hk.2 hk.1)
  rw [pow_succ Q 2,sq Q,coeffX_mul]
  apply Finset.dvd_sum
  intro i hi
  rw [Finset.mem_range] at hi
  rw [coeffX_mul,Finset.sum_mul]
  apply Finset.dvd_sum
  intro j hj
  rw [Finset.mem_range] at hj
  by_cases hu : j < 3 ∧ j < n
  · by_cases hv : i-j < 3 ∧ i-j < n
    · exact dvd_mul_of_dvd_left (ht _ _ hu hv) _
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left (ht _ _ hu (by omega)) _
  rw [mul_assoc]
  exact dvd_mul_of_dvd_right (ht _ _ (by omega) (by omega)) _

end J2.TwentyFour396
