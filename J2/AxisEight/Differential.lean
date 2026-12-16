module

public import J2.AxisEight.Cubic
public import J2.IntegralAxis.Root

/-! # The scalar third-order equation for the cubic root at the eightfold point -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] [CharZero K] {P Q U V : Plane K} {J j h a b c d e : K}
    {A B F G H I M N T R W L : K[X]} {k i n m : ℕ}
    {f g r t φ ψ : K[X]} {q : ℕ}
open GD
local notation "D" => GD.radial

omit [CharZero K] in
theorem rhs_third (hf : Agree q f (φ^3)) (t : K[X]) :
    Agree q (3*f*(4*t-D t)-4*(24*f-D f)*t) (3*φ^2*rhs t φ) := by
  have ht := (((Agree.refl 3).mul hf).mul (Agree.refl (4*t-D t))).sub
    (((Agree.refl 4).mul (((Agree.refl 24).mul hf).sub hf.radial)).mul (Agree.refl t))
  convert ht using 1
  simp only [rhs,GD.radial,derivative_pow]
  norm_num [map_ofNat]
  ring

theorem Window.equation (h : Window A B F G H I M N j)
    (hφ : φ.eval 0 ≠ 0) (hf : Agree 18 (reflect 24 A) (φ^3)) :
    ∃ r t : K[X], r.natDegree ≤ 2 ∧ r.coeff 0 ≠ 0 ∧ t.natDegree ≤ 4 ∧
      Agree 18 (4*flow3 r φ) (-rhs t φ) := by
  obtain ⟨R,T,c,hr,ht,he,hb⟩ := h.response
  refine ⟨_,_,natDegree_reflect_le.trans (max_le le_rfl hr.le),?_,
    natDegree_reflect_le.trans (max_le le_rfl ht),?_⟩
  · rw [coeff_reflect,revAt_le (by decide),Nat.sub_zero,← hr,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < R.natDegree))
  have hw := congrArg (Polynomial.reflect 27) hb
  rw [← Nat.cast_ofNat (R := Polynomial K) (n := 4),mirror_nat,Nat.cast_ofNat,reflect_sub,
    reflect_neg,reverse_br h.da.le ht,reflect_C] at hw
  have hz : Agree 18 (4*reflect 27 (thrice R 1 F H M)) (-reflect 27 (br 3 4 A T)) := by
    rw [hw,reverse_br h.da.le ht]
    unfold Agree
    rw [sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _)
  rw [reverse_br h.da.le ht] at hz
  apply cancel_jet (f := 3*φ^2) (by simp [hφ])
  rw [mul_left_comm _ 4,mul_neg]
  have ht' := rhs_third hf (reflect 4 T)
  have hn : Agree 18 (-(3*reflect 24 A*(4*reflect 4 T-D (reflect 4 T))-
      4*(24*reflect 24 A-D (reflect 24 A))*reflect 4 T)) (-(3*φ^2*rhs (reflect 4 T) φ)) := by
    simpa using (Agree.refl 0).sub ht'
  exact ((Agree.refl _).mul (h.flow hr.le he hφ hf)).symm.trans (hz.trans hn)

end J2.AxisEight
