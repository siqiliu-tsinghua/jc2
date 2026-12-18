module

public import J2.Seven348.Triple.Covariance

/-! # The centered difference of the two monic cubics -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {T M G U B D E : K[X]} {z y g h k u w i j a b c d ε : K}

def cubic (x t u : K) : K[X] := X^3+C x*X^2+C t*X+C u
def square (v : K) : K[X] := X^2+C v

theorem cubic_form (hm : T.Monic) (hd : T.natDegree = 3) :
    T = cubic (T.coeff 2) (T.coeff 1) (T.coeff 0) := by
  have h := T.as_sum_range_C_mul_X_pow' (n := 4) (by omega)
  have hc : T.coeff 3 = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add,hc,map_one] at h
  unfold cubic
  linear_combination h

theorem model_difference (f : Datum T M U B c)
    (ha : M.coeff 2-T.coeff 2 = a) (hb : 2*a*b = -(M.coeff 1-T.coeff 1)) :
    ∃ v, affineRow a b (a^3)⁻¹ M = affineRow a b (a^3)⁻¹ T+square v := by
  have hn : a ≠ 0 := ha ▸ f.apart
  let v := (a^3)⁻¹*(a*b^2+(M.coeff 1-T.coeff 1)*b+(M.coeff 0-T.coeff 0))
  have hp : M-T = C a*X^2+C (M.coeff 1-T.coeff 1)*X+C (M.coeff 0-T.coeff 0) := by
    rw [← ha,map_sub,map_sub,map_sub]
    have h₁ := cubic_form f.mother f.size
    have h₂ := cubic_form f.monic f.degree
    unfold cubic at h₁ h₂
    linear_combination h₁-h₂
  refine ⟨v,?_⟩
  rw [← sub_eq_iff_eq_add',affineRow,affineRow,← mul_sub,← sub_comp,hp,square]
  have he : C (a^3)⁻¹*C a^3 = 1 := by
    rw [← map_pow,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ hn),map_one]
  have hh := congrArg C hb
  rw [map_mul,map_mul,map_ofNat,map_neg] at hh
  unfold v
  simp only [add_comp,mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,map_add]
  linear_combination X^2*he+C (a^3)⁻¹*C a*X*hh

theorem normalized [CharP K 17] (f : Datum T M U B c) :
    ∃ (x t u v : K) (U B : K[X]),
      Datum (cubic x t u) (cubic x t u+square v) U B c := by
  let a := M.coeff 2-T.coeff 2
  let b := -(M.coeff 1-T.coeff 1)/(2*a)
  have ha : a ≠ 0 := f.apart
  have hh := inv_ne_zero (pow_ne_zero 3 ha)
  have hu := pow_ne_zero 2 ha
  obtain ⟨v,hv⟩ := model_difference f (rfl : M.coeff 2-T.coeff 2 = a)
    (b := b) (mul_div_cancel₀ _ (mul_ne_zero (number_ne (by decide)) ha))
  have he : (affineRow a b (a^3)⁻¹ M).coeff 2-(affineRow a b (a^3)⁻¹ T).coeff 2 = 1 := by
    rw [hv,coeff_add,add_sub_cancel_left,square,coeff_add,coeff_X_pow_self,coeff_C]
    simp
  have ht := change_monic (b := b) ha f.monic f.degree
  have hd := (change_degree ha hh b T).trans f.degree
  refine ⟨(affineRow a b (a^3)⁻¹ T).coeff 2,(affineRow a b (a^3)⁻¹ T).coeff 1,
    (affineRow a b (a^3)⁻¹ T).coeff 0,v,affineRow a b (a^2) U,affineRow a b (a^3)⁻¹ B,?_⟩
  rw [← cubic_form ht hd,← hv]
  refine ⟨ht,hd,change_monic ha f.mother f.size,(change_degree ha hh b M).trans f.size,
    by rw [he]; exact one_ne_zero,f.points.affine ha _ _,
    (change_degree ha hu b U).trans_le f.first,(change_degree ha hh b B).trans_le f.fifth,
    ?_,f.nonzero.imp_right (Or.imp (change_ne ha hu b) (change_ne ha hh b)),?_⟩
  · rw [change_twoFactor ha,change_degree ha hh]
    exact f.low
  intro y hy
  rw [change_value (a := a) (b := b) (y := y) rfl] at hy
  rw [change_twoFactor ha]
  exact (f.localAt _ ((mul_eq_zero.mp hy).resolve_left hh)).affine ha rfl rfl he

end J2.Seven348.Triple
