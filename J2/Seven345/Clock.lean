module

public import J2.Seven345.Compare
public import J2.TwoTwentyEight.PairFactor
import J2.Seven345.Certificate

/-! # Normalizing the two endpoint constraints in the four-light-root clock -/

@[expose] public section
noncomputable section
namespace J2.Seven345
open Polynomial Poles TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {f M : K[X]} {J u : K}

theorem clock (h : Face 3 5 3 2 18 P Q f J) (d : PairFactor f M 7 4)
    (hs : ∀ t : K, t ≠ 0 → t ≠ 1 → f.rootMultiplicity t ≤ 1)
    (hu : u^5 = 1) (hr : ratio M = u^3)
    (he : u*(logUnit M 0 (-1)+6) = logUnit M 1 1-6) : False := by
  obtain ⟨T,hd,ht⟩ := d.reduce h (by decide) hs
  have h₀ := d.left
  have h₁ := d.right
  have hl := logarithms h₀ h₁ he
  let c := M.eval 0
  have hc : c ≠ 0 := h₀
  have hx : Light (C c⁻¹*M) (C c*T) u := by
    refine ⟨(natDegree_C_mul_le ..).trans d.degree.le,(natDegree_C_mul_le ..).trans (by omega),
      hu,?_,?_,?_,?_⟩
    · rw [coeff_C_mul,coeff_zero_eq_eval_zero]
      exact inv_mul_cancel₀ hc
    · rw [eval_mul,eval_C,← hr,ratio,div_eq_mul_inv,mul_comm]
    · have hj : M.coeff 1 = (derivative M).eval 0 := by
        rw [← coeff_zero_eq_eval_zero,coeff_derivative]
        simp
      rw [derivative_C_mul,eval_mul,eval_C,coeff_C_mul,← hr,ratio,hj]
      dsimp [c]
      rw [mul_comm (M.eval 0)⁻¹ ((derivative M).eval 0),← div_eq_mul_inv,hl]
      field_simp
      ring
    change 11*(derivative (span K)*(C c⁻¹*M)*(C c*T)) -
      span K*derivative (C c⁻¹*M)*(C c*T) - 3*(span K*(C c⁻¹*M)*derivative (C c*T))-1 = 0
    rw [derivative_C_mul,derivative_C_mul]
    norm_num at ht
    have hi : C c⁻¹*C c = (1 : K[X]) := by rw [← map_mul,inv_mul_cancel₀ hc,map_one]
    linear_combination C c⁻¹*C c*ht + hi
  obtain ⟨σ,hp,hq⟩ := Elim.encode hx
  exact Elim.impossible hp hq

end J2.Seven345
