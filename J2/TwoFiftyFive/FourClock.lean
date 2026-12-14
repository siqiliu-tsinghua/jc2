module

public import J2.Poles.DoubleReduction

/-! # Two high coefficients of the clock at a pair of fourfold orbits -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive
open Polynomial

variable {K : Type*} [Field K] {x y a b : K} {G f S : Polynomial K}

def pair4 (a b : K) : Polynomial K := (X^4-C a)*(X^4-C b)

theorem pair4_monic (a b : K) : (pair4 a b).Monic :=
  (monic_X_pow_sub_C a (by decide : 4 ≠ 0)).mul (monic_X_pow_sub_C b (by decide : 4 ≠ 0))

theorem pair4_degree (a b : K) : (pair4 a b).natDegree = 8 := by
  rw [pair4,natDegree_mul (X_pow_sub_C_ne_zero (by decide) a)
    (X_pow_sub_C_ne_zero (by decide) b),natDegree_X_pow_sub_C,natDegree_X_pow_sub_C]

variable [CharZero K]

theorem four_rows (hd : G.natDegree = 4)
    (h : (9 * derivative (X^8-C x*X^4+C y) * X - 4*(X^8-C x*X^4+C y))*G -
      17*((X^8-C x*X^4+C y)*X)*derivative G = 1) : 4*x^2 = 17*y := by
  have he : 68*(X^8*G)-32*(C x*(X^4*G))-4*(C y*G)
      - 17*(X^9*derivative G-C x*(X^5*derivative G)+C y*(X*derivative G)) = 1 := by
    norm_num [derivative_pow,derivative_mul,map_ofNat] at h
    linear_combination h
  have h₀ := congrArg (fun p : Polynomial K => p.coeff 0) he
  have h₄ := congrArg (fun p : Polynomial K => p.coeff 4) he
  have h₈ := congrArg (fun p : Polynomial K => p.coeff 8) he
  have hz : G.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',
    coeff_X_mul,coeff_derivative,hz,coeff_one] at h₀ h₄ h₈
  have hn : G.coeff 0 ≠ 0 := by intro h'; simp [h'] at h₀
  apply mul_right_cancel₀ hn
  linear_combination -x*h₄/8-y*h₈/4

theorem four_clock [IsAlgClosed K] (h : Clock 13 17 f S 1) (hd : f.natDegree = 17)
    (ho : ∀ z, f.rootMultiplicity z ≤ 2) (hf : f = (pair4 a b)^2*X) :
    4*(a+b)^2 = 17*(a*b) := by
  obtain ⟨G,_,hg,he⟩ := h.double_reduction (pair4_monic a b) monic_X
    (by rw [pair4_degree,natDegree_X]; decide) hf ho
    (fun z => (order_le_degree _ _).trans (by rw [natDegree_X]))
  rw [hd,pair4_degree,natDegree_X] at hg
  rw [show pair4 a b = X^8-C (a+b)*X^4+C (a*b) by simp only [pair4,map_add,map_mul]; ring] at he
  apply four_rows (G := G) (by omega)
  norm_num only [Nat.cast_ofNat,derivative_X,mul_one] at he
  linear_combination he

end J2.TwoFiftyFive
