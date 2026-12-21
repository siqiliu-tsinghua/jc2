module

public import J2.ThreeNinetyOne.Eleven.ResponseReduce
public import J2.ThreeNinetyOne.Eleven.Conditions
public import J2.ThreeNinetyOne.Eleven.Nonzero

import J2.Good.JetReduction
/-! # A unit fourth root over the valuation ring -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good

variable {K : Type*} [Field K]
    {P Q R H U V W A B : Plane K} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}

open IsLocalRing

variable {d₁ : K[X]} [CharZero K] [IsAlgClosed K]

theorem Conditions.unit_rows (x : Conditions f g h d₁ w l t β z J u v c d)
    {O : ValuationSubring K} [CharP (ResidueField O) 7] :
    ∃ (a : K) (F G H : Polynomial O) (L : Polynomial (ResidueField O)),
      a ≠ 0 ∧ H.coeff 0 = 1 ∧ Model (F.map (residue O)) (G.map (residue O)) L ∧
      F.map O.subtype = Good.dilate a (C (β⁻¹^4)*f) ∧
      G.map O.subtype = Good.dilate a (C (β⁻¹^5)*g) ∧
      Agree 49 (H.map O.subtype) (C β⁻¹*Good.dilate a h) ∧
      Agree 49 ((H.map (residue O))^4) (F.map (residue O)) := by
  let f₀ := C (β⁻¹^4)*f
  let g₀ := C (β⁻¹^5)*g
  have hf : Agree 49 f₀ ((C β⁻¹*h)^4) := by
    rw [mul_pow,← map_pow]
    exact (Agree.refl _).mul (x.fourth.lower (by decide))
  have hg : Agree 49 g₀ ((C β⁻¹*h)^5) := by
    rw [mul_pow,← map_pow]
    exact (Agree.refl _).mul x.fifth
  have hx : f₀.coeff 0 = 1 := by
    rw [hf.coeff (by decide : 0 < 49),coeff_zero_eq_eval_zero]
    simp [x.origin,x.nz]
  have hy : g₀.coeff 0 = 1 := by
    rw [hg.coeff (by decide : 0 < 49),coeff_zero_eq_eval_zero]
    simp [x.origin,x.nz]
  have hj : β⁻¹^5*β⁻¹^4*(-J) ≠ 0 := mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (inv_ne_zero x.nz)) (pow_ne_zero _ (inv_ne_zero x.nz))) (neg_ne_zero.mpr x.jn)
  have he : GD.theta 5 4 f₀ g₀ = C (β⁻¹^5*β⁻¹^4*(-J))*X^49 := by
    unfold f₀ g₀
    rw [GD.theta_scale,show GD.theta 5 4 (C (β⁻¹^4)*f) g = C (β⁻¹^4)*GD.theta 5 4 f g by
      simp only [GD.theta_eq,derivative_C_mul]; ring,x.top,map_mul,map_mul]
    ring
  obtain ⟨a,F,G,L,ha,hF,hG,h₀,hm⟩ := reduce_rows (residue O) hx hy
    ((natDegree_C_mul_le _ _).trans x.df.le) ((natDegree_C_mul_le _ _).trans x.dg.le) hj he
  have ht : Agree 49 (C β⁻¹*Good.dilate a h * F.map O.subtype) (G.map O.subtype) := by
    rw [hF,hG,← dilate_C a β⁻¹,← map_mul,← map_mul]
    apply agree_dilate
    have hi := (Agree.refl (C β⁻¹*h)).mul hf
    rw [← pow_succ'] at hi
    exact hi.trans hg.symm
  obtain ⟨H,hH⟩ := integral_jet O.subtype h₀ ht
  have hc : H.coeff 0 = 1 := by
    apply O.subtype_injective
    rw [← coeff_map,hH.coeff (by decide : 0 < 49),coeff_C_mul,coeff_dilate,pow_zero,
      mul_one,coeff_zero_eq_eval_zero,x.origin,inv_mul_cancel₀ x.nz,map_one]
  refine ⟨a,F,G,H,L,ha,hc,hm,hF,hG,hH,?_⟩
  rw [← Polynomial.map_pow]
  apply Agree.map
  apply Agree.of_map O.subtype O.subtype_injective
  rw [Polynomial.map_pow,hF]
  apply (hH.pow 4).trans
  simpa only [map_pow,map_mul,dilate_C] using agree_dilate hf.symm a

end J2.ThreeNinetyOne.Eleven
