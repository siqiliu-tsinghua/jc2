module

public import J2.ThreeNinetyOne.Eleven.Divided
public import J2.Good.IntegralJet

/-! # Dilation and change of representative for each response -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good

variable {K : Type*} [Field K]
    {P Q R H U V W A B : Plane K} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}

theorem radial_scaled (a d : K) (h : K[X]) :
    GD.radial (C a*Good.dilate d h) = C a*Good.dilate d (GD.radial h) := by
  simp only [GD.radial,derivative_C_mul,derivative_dilate,map_mul,dilate_X]
  ring

theorem drift_scaled (i j : ℕ) (u v a b d : K) (h : K[X]) :
    drift i j (b*u) (b*d*v) (C a*Good.dilate d h) = C (a*b)*Good.dilate d (drift i j u v h) := by
  simp only [drift,radial_scaled,map_add,map_sub,map_mul,map_natCast,map_ofNat,dilate_X,dilate_C]
  ring

theorem second_scaled (u v z a b d : K) (h : K[X]) :
    secondDrive (C a*Good.dilate d h) (b*u) (b*d*v) ((b*d)^2*z) =
      C (a*b^2)*Good.dilate d (secondDrive h u v z) := by
  unfold secondDrive drive₂
  rw [drift_scaled,drift_scaled,radial_scaled]
  simp only [map_sub,map_mul,map_pow,map_ofNat,dilate_X,dilate_C]
  ring

theorem third_scaled (u v z a b d : K) (h : K[X]) :
    thirdDrive (C a*Good.dilate d h) (b*u) (b*d*v) ((b*d)^2*z) =
      C (a*b^3)*Good.dilate d (thirdDrive h u v z) := by
  unfold thirdDrive drive₃
  simp only [drift_scaled,radial_scaled]
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,dilate_X,dilate_C]
  ring

theorem second_congr (hh : Agree n h g) (u v z : K) :
    Agree n (secondDrive h u v z) (secondDrive g u v z) :=
  (drift_congr (drift_congr hh 6 1 u v) 6 0 u v).sub
    ((Agree.refl _).mul ((Agree.refl _).mul (hh.radial.sub ((Agree.refl _).mul hh))))

theorem third_congr (hh : Agree n h g) (u v z : K) :
    Agree n (thirdDrive h u v z) (thirdDrive g u v z) := by
  have ht := drift_congr (drift_congr hh 6 1 u v) 6 0 u v
  exact (((drift_congr ht 6 0 u v).sub ((Agree.refl _).mul ht)).sub
    ((Agree.refl _).mul ((Agree.refl _).mul hh))).sub
    ((Agree.refl _).mul ((Agree.refl _).mul (hh.radial.sub ((Agree.refl _).mul hh))))

theorem Response.replace (hh : Response m e k h r s T J) (ha : Agree (e+12) g h)
    (ht : Agree (e+12) M T) : Response m e k g r s M J := by
  refine ⟨hh.dr, hh.ds, hh.deriv, ?_, ?_⟩
  · rw [ha.coeff (by omega : 0 < e+12)]
    exact hh.low.trans ((Agree.refl _).mul ((ha.symm.lower (by omega)).pow m))
  exact (((ha.mul (Agree.refl _)).sub (ha.radial.mul (Agree.refl _))).trans
    hh.equation).trans ((Agree.refl _).mul ht.symm)

theorem agree_dilate (hg : Agree n f g) (d : K) :
    Agree n (Good.dilate d f) (Good.dilate d g) := agree_stretch hg d

theorem Response.scale (hh : Response m e k h r s T J) (a b d : K) (ha : α ≠ 0) :
    Response m e k (C a*Good.dilate d h) (C b*Good.dilate d r) (C b*Good.dilate d s)
      (C (a*α)*Good.dilate d T) (b*(J*d^e/α)) := by
  refine ⟨(natDegree_C_mul_le _ _).trans ((stretch_degree d r).trans hh.dr),
    (natDegree_C_mul_le _ _).trans ((stretch_degree d s).trans hh.ds), ?_, ?_, ?_⟩
  · rw [radial_scaled,hh.deriv,map_mul,map_natCast]
    ring
  · have he := (Agree.refl (C (a^m*b))).mul (agree_dilate hh.low d)
    simp only [coeff_C_mul,coeff_dilate,pow_zero,mul_one,map_mul,map_pow,dilate_C] at he ⊢
    convert he using 1 <;> ring
  have he := (Agree.refl (C (a*b))).mul (agree_dilate hh.equation d)
  have hc : b*(J*d^e/α)*(a*α) = a*b*J*d^e := by field_simp
  rw [radial_scaled,show C (b*(J*d^e/α))*X^e*(C (a*α)*Good.dilate d T) =
    C (b*(J*d^e/α)*(a*α))*X^e*Good.dilate d T by simp only [map_mul]; ring,hc]
  simp only [map_sub,map_mul,map_pow,dilate_X,dilate_C] at he ⊢
  convert he using 1 <;> ring

end J2.ThreeNinetyOne.Eleven
