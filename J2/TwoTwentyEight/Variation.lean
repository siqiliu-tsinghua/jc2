module

public import J2.GD.QuadraticVariation
public import J2.Residue.FirstVariation
public import J2.Eleven.Variation

/-! # The first variation of the elevenfold angle detected by its third moment -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial GD Residue

variable {K : Type*} [Field K] [CharZero K] {A B a b N R S f g l : Polynomial K} {u L k c : K}

theorem variation_shape (hL : 3*A*derivative B-4*derivative A*B = C L)
    (h : Eleven.Variation 6 A B a b) (ha : 1 < A.natDegree)
    (hz : A.coeff 0 = 0) (ha' : a.natDegree ≤ A.natDegree+1)
    (ha₀ : X^2 ∣ a) (hb₀ : b.coeff 0 = 0) :
    ∃ k c : K, 4*B*a-3*A*b = C k*X^2+C c*A^2 ∧
      C L*a = -C k*(X^2*derivative A-X*A) := by
  let N := 4*B*a-3*A*b
  have hN : X^2 ∣ N := by
    refine dvd_sub (dvd_mul_of_dvd_right ha₀ _) ?_
    rw [sq,mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (X_dvd_iff.mpr hz) (X_dvd_iff.mpr hb₀)) _
  have ht : theta 2 1 A N = -2*C L*(X*a) := by
    unfold Eleven.Variation at h
    rw [theta_eq]
    unfold N
    simp only [map_sub,derivative_mul,derivative_ofNat]
    norm_num at h ⊢
    linear_combination X*A*h - 2*X*a*hL
  obtain ⟨k,c,hc⟩ := quadratic_variation ha hz hN (by
    rw [ht,show (-2:Polynomial K)*C L = C (-2*L) by rw [map_mul,map_neg,map_ofNat]]
    apply (natDegree_C_mul_le ..).trans
    have := natDegree_mul_le (p := (X:Polynomial K)) (q := a)
    rw [natDegree_X] at this
    omega)
  refine ⟨k,c,hc,?_⟩
  rw [hc,theta_eq] at ht
  simp only [derivative_add,derivative_mul,derivative_pow,derivative_X,derivative_C] at ht
  norm_num at ht
  simp only [map_ofNat] at ht
  apply mul_left_cancel₀ (mul_ne_zero (show (2:Polynomial K) ≠ 0 by norm_num) X_ne_zero)
  linear_combination ht

theorem variation_zero (hL : 3*A*derivative B-4*derivative A*B = C L) (hn : L ≠ 0)
    (ha : 1 < A.natDegree) (hk : 4*B*a-3*A*b = C k*X^2+C c*A^2)
    (he : C L*a = -C k*(X^2*derivative A-X*A))
    (hv : NoResidue (A^2) (A*(X^3*b)-a*(X^3*B)))
    (h₄ : ¬ NoResidue A (X^4*B)) : a = 0 := by
  have hs := (hv.scale (3*L)).sub ((NoResidue.differential ha (X^5*B)).scale (-3*k))
  have hz : NoResidue (A^2) (C (16*k)*(A*(X^4*B))) := by
    apply hs.congr
    refine ⟨C c*C L*X^3,?_⟩
    simp only [map_mul,map_neg,map_ofNat,derivative_mul,derivative_pow,derivative_X]
    norm_num
    simp only [map_ofNat]
    linear_combination C L*X^3*hk - X^3*B*he - C k*X^5*hL
  have hk₀ : k = 0 := by
    by_contra h
    exact h₄ ((hz.unscale (mul_ne_zero (by norm_num) h)).cancel ha)
  rw [hk₀,map_zero,neg_zero,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (C_ne_zero.mpr hn)

end J2.TwoTwentyEight
