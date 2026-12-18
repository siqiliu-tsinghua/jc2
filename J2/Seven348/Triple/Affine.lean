module

public import J2.Seven348.Triple.Reduction
public import J2.Good.Dilation

/-! # Covariance of the two-factor operator and the second jets -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {T M G U B D E : K[X]} {z y g h k u w i j a b c d ε : K}

def affineRow (a b c : K) (T : K[X]) := C c*T.comp (C a*X+C b)

theorem change_degree (ha : a ≠ 0) (hc : c ≠ 0) (b : K) (T : K[X]) :
    (affineRow a b c T).natDegree = T.natDegree := by
  rw [affineRow,natDegree_C_mul hc,natDegree_comp,natDegree_add_C,natDegree_C_mul_X _ ha,mul_one]

theorem change_ne (ha : a ≠ 0) (hc : c ≠ 0) (b : K) (hT : T ≠ 0) :
    affineRow a b c T ≠ 0 := by
  unfold affineRow
  refine mul_ne_zero (C_ne_zero.mpr hc) ?_
  intro hz
  have he := congrArg natDegree ((comp_eq_zero_iff.mp hz).resolve_left hT).2
  rw [natDegree_add_C,natDegree_C_mul_X _ ha,natDegree_C] at he
  contradiction

theorem change_value (hz : a*y+b = z) (c : K) (T : K[X]) :
    (affineRow a b c T).eval y = c*T.eval z := by
  rw [affineRow,eval_mul,eval_C,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_C,hz]

theorem change_derivative (a b c : K) (T : K[X]) :
    derivative (affineRow a b c T) = C (a*c)*(derivative T).comp (C a*X+C b) := by
  rw [affineRow,derivative_C_mul,derivative_comp,derivative_add,derivative_C,
    derivative_C_mul,derivative_X,map_mul]
  ring

theorem change_first (hz : a*y+b = z) (c : K) (T : K[X]) :
    (derivative (affineRow a b c T)).eval y = a*c*(derivative T).eval z := by
  rw [change_derivative,eval_mul,eval_C,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_C,hz]

theorem change_tay (hz : a*y+b = z) (c : K) (T : K[X]) (n : ℕ) :
    (taylor y (affineRow a b c T)).coeff n = c*(taylor z T).coeff n*a^n := by
  have ht : taylor y (T.comp (C a*X+C b)) = Good.dilate a (taylor z T) := by
    change (T.comp _).comp (X+C y) = (T.comp (X+C z)).comp (C a*X)
    rw [comp_assoc,comp_assoc,add_comp,mul_comp,C_comp,X_comp,C_comp,add_comp,X_comp,C_comp,
      ← hz,map_add,map_mul]
    ring_nf
  rw [affineRow,taylor_mul,taylor_C,ht,coeff_C_mul,Good.coeff_dilate,mul_assoc]

theorem change_monic (ha : a ≠ 0) (ht : T.Monic) (hd : T.natDegree = 3) :
    (affineRow a b (a^3)⁻¹ T).Monic := by
  rw [Monic,← coeff_natDegree,change_degree ha (inv_ne_zero (pow_ne_zero _ ha)),hd]
  have he := change_tay (show a*0+b=b by ring) (a^3)⁻¹ T 3
  rw [taylor_zero,← hd,coeff_taylor_natDegree,ht.leadingCoeff,hd] at he
  rw [he]
  field_simp

theorem change_twoFactor (ha : a ≠ 0) (b : K) (T M U : K[X]) :
    GD.twoFactor 2 9 1 (affineRow a b (a^3)⁻¹ T) (affineRow a b (a^3)⁻¹ M) (affineRow a b (a^2) U) =
      affineRow a b (a^3)⁻¹ (GD.twoFactor 2 9 1 T M U) := by
  rw [GD.twoFactor,change_derivative,change_derivative,change_derivative,GD.twoFactor]
  have he : C a^3*C (a^3)⁻¹ = 1 := by rw [← map_pow,← map_mul,mul_inv_cancel₀
    (pow_ne_zero _ ha),map_one]
  unfold affineRow
  simp only [sub_comp,mul_comp,natCast_comp,map_mul,map_pow]
  let Y := C a*X+C b
  linear_combination C (a^3)⁻¹ *
    (2*T.comp Y*M.comp Y*(derivative U).comp Y-9*(derivative T).comp Y*M.comp Y*U.comp Y-
      T.comp Y*(derivative M).comp Y*U.comp Y)*he

end J2.Seven348.Triple
