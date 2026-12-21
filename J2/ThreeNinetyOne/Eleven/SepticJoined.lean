module

public import J2.ThreeNinetyOne.Eleven.Direction

/-! # The six coupled coefficients under rescaling -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

variable {J β : K} {s y : K[X]}

def rest2 (h w : K[X]) (u v z J : K) :=
  shifted 7 37 h w - 7*C J*secondDrive h u v z

def rest3 (h l : K[X]) (u v z J : K) :=
  shifted 6 31 h l - (-6*C J*thirdDrive h u v z)

/-- Both tails with a common source. Here the constant term of the root
and the first velocity are allowed to change independently. -/
structure Joined (h w l : K[X]) (u v z J c e : K) : Prop where
  src : J ≠ 0
  two : Tail 7 37 38 h (7*C J*secondDrive h u v z) c w
  three : Tail 6 31 33 h (-6*C J*thirdDrive h u v z) e l
  six : Agree 18 (7*h*rest3 h l u v z J) (-9*drift 12 0 u v (h*rest2 h w u v z J))

theorem joined (x : Conditions f g h s w l t β z J u v c e) :
    Joined h w l u v z J c e := by
  refine ⟨x.jn,⟨?_,fun j hj => x.seventh j (by omega)⟩,
    ⟨?_,fun j hj => x.sixth j (by omega)⟩,?_⟩
  · simpa only [Agree,secondDrive,error₂,x.change] using x.two
  · simpa only [Agree,thirdDrive,error₃,x.change,neg_mul,sub_neg_eq_add] using x.three
  simpa only [rest2,rest3,secondDrive,thirdDrive,error₂,error₃,x.change,
    neg_mul,sub_neg_eq_add] using x.six

theorem shifted_scale (h w : K[X]) (m n : ℕ) (a b d : K) :
    shifted m n (C a*Good.dilate d h) (C b*Good.dilate d w) =
      C (a*b)*Good.dilate d (shifted m n h w) := by
  simp only [shifted,radial_scaled,map_mul,map_sub,map_add,map_natCast]
  ring

theorem tail_scale (x : Tail m n k h y c w) (ha : a ≠ 0) (b : K) (hd : d ≠ 0) :
    Tail m n k (C a*Good.dilate d h) (C (a*b)*Good.dilate d y)
      (b*c/(d^n*a^m)) (C b*Good.dilate d w) := by
  refine ⟨by rw [shifted_scale]; exact (Agree.refl _).mul (agree_dilate x.eqn d),?_⟩
  intro j hj
  rw [coeff_C_mul,coeff_dilate,x.values _ hj,mul_pow,← map_pow,← map_pow,
    coeff_C_mul,coeff_dilate,pow_add]
  field_simp

theorem Joined.scale (x : Joined h w l u v z J c e) (ha : a ≠ 0) (b : K) (hd : d ≠ 0) :
    Joined (C a*Good.dilate d h) (C (b^2)*Good.dilate d w) (C (b^3)*Good.dilate d l)
      (b*u) (b*d*v) ((b*d)^2*z) J (b^2*c/(d^37*a^7)) (b^3*e/(d^31*a^6)) := by
  have st (i : ℕ) (x : K[X]) (j : K[X]) (hx : j = C (a*b^i)*Good.dilate d x)
      (k : K[X]) (hk : Good.dilate d k = k) :
      k*C J*j = C (a*b^i)*Good.dilate d (k*C J*x) := by
    rw [hx,map_mul (Good.dilate d),map_mul (Good.dilate d),hk,dilate_C]
    ring
  have h₂ := st 2 _ _ (second_scaled u v z a b d h) 7 (by rw [map_ofNat])
  have h₃ := st 3 _ _ (third_scaled u v z a b d h) (-6) (by rw [map_neg,map_ofNat])
  refine ⟨x.src,by rw [h₂]; exact tail_scale x.two ha _ hd,
    by rw [h₃]; exact tail_scale x.three ha _ hd,?_⟩
  have h₆ := (Agree.refl (C (a^2*b^3))).mul (agree_dilate x.six d)
  unfold rest2 rest3
  rw [shifted_scale,shifted_scale,h₂,h₃,← mul_sub,← mul_sub,
    ← map_sub,← map_sub,← mul_assoc (C a * Good.dilate d h)]
  change Agree 18 (7*_*(C (a*b^3)*Good.dilate d (rest3 h l u v z J)))
    (-9 * drift 12 0 (b*u) (b*d*v) (_ * Good.dilate d (rest2 h w u v z J)))
  rw [show C a*Good.dilate d h*C (a*b^2)*Good.dilate d (rest2 h w u v z J) =
    C (a^2*b^2)*Good.dilate d (h*rest2 h w u v z J) by simp only [map_mul,map_pow]; ring,
    drift_scaled]
  simp only [map_mul (Good.dilate d),map_ofNat,map_neg] at h₆
  convert h₆ using 1 <;> simp only [map_mul,map_pow] <;> ring

theorem from_origin (x : Lifted O f g h u v z F G H U V Z) :
    ∃ h' w l J c e, Agree 49 h h' ∧ Agree 55 (h'^4) f ∧
      Joined h' w l 1 (v/u) (z/u^2) J c e := by
  obtain ⟨f₀,g₀,r,s,w,l,t,β,z₀,J,u₀,v₀,c,e,a,b,hx,ha,hb,hr,rfl,rfl,rfl⟩ := x.origin
  have hn := right_ne_zero_of_mul x.nonzero
  have hy := (joined hx).scale (inv_ne_zero hx.nz) u₀⁻¹ ha
  rw [inv_mul_cancel₀ hn,
    show u₀⁻¹*a*v₀ = b*a*v₀/(b*u₀) by field_simp,
    show (u₀⁻¹*a)^2*z₀ = (b*a)^2*z₀/(b*u₀)^2 by field_simp] at hy
  refine ⟨_,_,_,_,_,_,hr,?_,hy⟩
  have he : Agree 55 ((C β⁻¹*Good.dilate a r)^4) (C (β⁻¹^4)*Good.dilate a f₀) := by
    rw [mul_pow,← map_pow,← map_pow]
    exact (Agree.refl _).mul (agree_dilate hx.fourth.symm a)
  have hi := (he.symm.lower (by decide : 49 ≤ 55)).trans ((hr.pow 4).symm.trans x.fourth)
  have hd := (natDegree_C_mul_le (β⁻¹^4) (Good.dilate a f₀)).trans
    ((stretch_degree _ _).trans hx.df.le)
  have eq : C (β⁻¹^4)*Good.dilate a f₀ = f := by
    ext i
    by_cases h₁ : i < 49
    · exact hi.coeff h₁
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : 22 < i)),
      coeff_eq_zero_of_natDegree_lt (x.df.trans_lt (by omega))]
  rwa [eq] at he

end Septic

end J2.ThreeNinetyOne.Eleven
