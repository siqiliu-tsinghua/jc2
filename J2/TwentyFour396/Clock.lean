module

public import J2.TwentyFour396.Site
public import J2.Univariate.Clock
import J2.GD.Positive.Theta

/-! # Reading the equation for the two positions straight from the polynomial clock -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396.Site
open Polynomial GD

variable {K : Type*} [Field K] {w : K} {S : K[X]}

def column (w : K) : K[X] := (X^3-1)^7*(X^3-C w)

private theorem cleared (h : Clock 5 3 (column w) S 1) :
    let V := -3*S
    C w*GD.radial V + X^3*(C (35*w+5)*V-C (w+1)*GD.radial V) + X^6*(GD.radial V-40*V) =
      C w*X-C (w+1)*X^4+X^7 := by
  have hn : (X^3-1 : K[X]) ≠ 0 := by
    intro hz
    have he := congrArg (fun p : K[X] => p.coeff 0) hz
    simp [coeff_X_pow] at he
  have he := h.eqn
  unfold column at he
  simp only [derivative_mul,derivative_pow,derivative_sub,derivative_one,derivative_C,
    derivative_X,map_one] at he
  norm_num [map_ofNat] at he
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero 6 hn)
  simp only [GD.radial,derivative_mul,derivative_neg,derivative_ofNat,map_add,map_mul,map_one,
    map_ofNat]
  linear_combination X*he

variable [CharZero K]

set_option maxHeartbeats 2000000 in
theorem clock (h : Clock 5 3 (column w) S 1) (hw : w ≠ 0) (ho : w ≠ 1) :
    equation w = 0 := by
  let V := -3*S
  have hd : S.natDegree ≤ 40 := by
    by_cases hh : 1 < S.natDegree
    · have hd (u : K) : (X^3-C u).natDegree = 3 := by
        rw [natDegree_sub_C,natDegree_X_pow]
      have hm (u : K) : X^3-C u ≠ 0 := by
        intro hz
        have hx := hd u
        rw [hz,natDegree_zero] at hx
        contradiction
      have hc : (column w).natDegree = 24 := by
        rw [column,← C_1 (R := K),natDegree_mul (pow_ne_zero _ (hm 1)) (hm _),
          natDegree_pow,hd,hd]
      have ha := h.degree (by rw [hc]; decide) hh
      omega
    omega
  have ht (j : ℕ) := congrArg (fun p : K[X] => p.coeff (3*j+1)) (cleared h)
  simp only [coeff_add,coeff_sub,coeff_X_pow_mul',coeff_C_mul,coeff_X_pow,coeff_X,
    coeff_ofNat_mul,GD.radial_coeff] at ht
  have hv : V.coeff 43 = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have hl : V.natDegree ≤ S.natDegree := by
      unfold V
      rw [← map_ofNat (C : K →+* K[X]) 3,← map_neg]
      exact natDegree_C_mul_le ..
    omega
  apply obstruction (fun i => V.coeff (3*i+1)) hw ho hv
  · have h0 := ht 0
    norm_num [V] at h0 ⊢
    linear_combination h0
  · have h1 := ht 1
    norm_num [V] at h1 ⊢
    linear_combination h1
  · have h2 := ht 2
    norm_num [V] at h2 ⊢
    linear_combination h2
  · have h3 := ht 3
    norm_num [V] at h3 ⊢
    linear_combination h3
  · have h4 := ht 4
    norm_num [V] at h4 ⊢
    linear_combination h4
  · have h5 := ht 5
    norm_num [V] at h5 ⊢
    linear_combination h5
  · have h6 := ht 6
    norm_num [V] at h6 ⊢
    linear_combination h6
  · have h7 := ht 7
    norm_num [V] at h7 ⊢
    linear_combination h7
  · have h8 := ht 8
    norm_num [V] at h8 ⊢
    linear_combination h8
  · have h9 := ht 9
    norm_num [V] at h9 ⊢
    linear_combination h9
  · have h10 := ht 10
    norm_num [V] at h10 ⊢
    linear_combination h10
  · have h11 := ht 11
    norm_num [V] at h11 ⊢
    linear_combination h11
  · have h12 := ht 12
    norm_num [V] at h12 ⊢
    linear_combination h12
  · have h13 := ht 13
    norm_num [V] at h13 ⊢
    linear_combination h13
  · have h14 := ht 14
    norm_num [V] at h14 ⊢
    linear_combination h14

end J2.TwentyFour396.Site
