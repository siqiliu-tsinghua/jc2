module

public import J2.TripleClock.Base
public import J2.Good.Primitive

/-! # Scaling the two marked roots and all three monic polynomials -/

@[expose] public section
noncomputable section
namespace J2.TripleClock
open Polynomial Eightfold Eightfold.Mother

variable {K : Type*} [Field K] {F L R V H S T : K[X]} {a b c d e z w u k l j : K}
    {i n m : ℕ}
open Good

def scale (n : ℕ) (d : K) (F : K[X]) : K[X] := C d^n*dilate d⁻¹ F

theorem scale_coeff (hd : d ≠ 0) (hi : i ≤ n) :
    (scale n d F).coeff i = F.coeff i*d^(n-i) := by
  rw [scale,← map_pow,coeff_C_mul,coeff_dilate,inv_pow,← div_eq_mul_inv,
    ← mul_div_assoc,mul_comm, mul_div_assoc,pow_sub₀ _ hd hi,div_eq_mul_inv]

theorem scale_monic (hd : d ≠ 0) (hf : F.Monic) (he : F.natDegree = n) :
    (scale n d F).Monic ∧ (scale n d F).natDegree = n := by
  have hu : (scale n d F).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [scale,← map_pow,coeff_C_mul,coeff_dilate,coeff_eq_zero_of_natDegree_lt (he.trans_lt hj),
      zero_mul,mul_zero]
  have hc : (scale n d F).coeff n = 1 := by
    rw [scale_coeff hd le_rfl,Nat.sub_self,pow_zero,mul_one,← he,hf.coeff_natDegree]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hu hc,
    natDegree_eq_of_le_of_coeff_ne_zero hu (hc.trans_ne one_ne_zero)⟩

theorem scale_eval (hd : d ≠ 0) (n : ℕ) (F : K[X]) (z : K) :
    (scale n d F).eval (z*d) = d^n*F.eval z := by
  rw [scale,eval_mul,eval_pow,eval_C,dilate,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,
    mul_left_comm,inv_mul_cancel₀ hd,mul_one]

theorem scale_deriv (hd : d ≠ 0) (n : ℕ) (F : K[X]) :
    derivative (scale (n+1) d F) = scale n d (derivative F) := by
  rw [scale,scale,← map_pow,derivative_C_mul,map_pow,pow_succ,derivative_dilate,← mul_assoc,
    mul_assoc (C d^n) (C d),← map_mul,mul_inv_cancel₀ hd,map_one,mul_one]

theorem scale_cubic (hd : d ≠ 0) (z w : K) :
    scale 3 d (cubic z w) = cubic (z*d) (w*d) := by
  simp only [scale,cubic,map_mul,map_sub,dilate_X,dilate_C]
  have hi : C d*C d⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hd,map_one]
  rw [show C d^3*(C d⁻¹*X*(C d⁻¹*X-C z)*(C d⁻¹*X-C w)) =
    (C d*C d⁻¹*X)*(C d*C d⁻¹*X-C z*C d)*(C d*C d⁻¹*X-C w*C d) by ring,hi,one_mul]

theorem Match.scale_by (h : Match z w k l L) (hd : d ≠ 0) :
    Match (z*d) (w*d) k l (scale 3 d L) := by
  refine ⟨h.first,h.other,?_,?_⟩
  · rw [scale_eval hd,scale_eval hd]
    linear_combination d^12*h.pair
  have he := scale_eval hd 3 L 0
  rw [zero_mul] at he
  rw [scale_eval hd,he]
  linear_combination d^12*h.third

theorem Model.scale_by (h : Model z w k l L R V) (hd : d ≠ 0) :
    Model (z*d) (w*d) k l (scale 3 d L) (scale 12 d R) (scale 22 d V) := by
  obtain ⟨hl,dl⟩ := scale_monic hd h.lm h.ld
  obtain ⟨hr,dr⟩ := scale_monic hd h.rm h.rd
  obtain ⟨hv,dv⟩ := scale_monic hd h.vm h.vd
  refine ⟨h.angles.scale_by hd,hl,dl,hr,dr,hv,dv,?_,?_⟩
  · obtain ⟨a,ha⟩ := h.clock
    refine ⟨d^17*a,?_⟩
    have he := congrArg (dilate d⁻¹) ha
    simp only [clockOp,map_sub,map_mul,map_ofNat,dilate_C] at he
    rw [← scale_cubic hd,clockOp,scale_deriv hd 2,scale_deriv hd 2,scale_deriv hd 11,map_mul,map_pow]
    unfold scale
    linear_combination C d^17*he
  have he := congrArg (dilate d⁻¹) h.equation
  simp only [aux,map_sub,map_mul,map_pow,map_ofNat] at he
  rw [← scale_cubic hd,aux,scale_deriv hd 2,scale_deriv hd 21]
  unfold scale
  linear_combination C d^24*he

end J2.TripleClock
