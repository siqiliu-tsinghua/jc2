module

public import J2.Mother26.Square

/-! # Two successive corrections inside the common pair of width bounds -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open MvPolynomial Residue Poles

variable {K : Type*} [Field K] {P Q T R U D E : Plane K} {f : Polynomial K}
    {a b d l J : K} {i : ℕ}

structure Square (P Q T R E : Plane K) (f : Polynomial K) (a b d l J : K) : Prop
    extends Window P Q f a b d J where
  cubic : Q^2-P^3 = x K^64*(C l*P)+x K^72*E
  eRim : Rim 24 E d
  eLow : Bound (inward 3 1) (tilt (-b) E) (-24)
  eNe : border E ≠ 0
  eLight : (border E).rootMultiplicity 0 = 9
  eHeavy : (border E).rootMultiplicity a = 39
  sq : P = T^2+x K^17*R
  leading : border T = f
  tRim : Rim 16 T d
  rRim : Rim 15 R d
  rDeg : (border R).natDegree = 30
  rLight : (border R).rootMultiplicity 0 = 6
  rHeavy : (border R).rootMultiplicity a = 24

theorem multiple (h : Rim i P d) (k : ℕ) : Rim i ((k:Plane K)*P) d := by
  simpa using h.C_mul (k:K)

theorem Window.bounds (h : Window P Q f a b d J)
    (he : Q^2-P^3 = x K^64*(C l*P)+x K^72*E) :
    Rim 24 E d ∧ Bound (inward 3 1) (tilt (-b) E) (-24) := by
  have hh : Q^2-P^3-x K^64*(C l*P) = x K^72*E := by rw [he,add_sub_cancel_left]
  constructor
  · have hu : Rim 96 (Q^2-P^3-x K^64*(C l*P)) d :=
      ((h.rightRim.power 2).sub (h.leftRim.power 3)).sub
        ((Rim.x_power 64 d).mul (h.leftRim.C_mul l))
    rw [hh] at hu
    exact DoubleRim.unpad hu rfl
  have hu := ((h.rightLow.pow 2).sub (h.leftLow.pow 3)).sub
    (((bound_x K (inward 3 1)).pow 64).mul (h.leftLow.C_mul l))
  have h₀ := congrArg (tilt (-b)) hh
  rw [map_sub,map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    show tilt (-b) (x K) = x K from subst_x _ _,show tilt (-b) (C l) = C l from subst_C _ _ _] at h₀
  rw [h₀] at hu
  exact hu.unpad_dir

variable [CharZero K]

theorem Frame.reduce [IsAlgClosed K] (h : Frame P Q f a J) :
    ∃ P Q T R E b d l, Square P Q T R E f a b d l J := by
  obtain ⟨P,Q,E,l,h₀,he,hn,hl,hr⟩ := h.normalize
  obtain ⟨b,d,hw⟩ := h₀.window
  have hd : x K^36 ∣ Q^2-P^3 := by
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 36 ≤ 64)) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 36 ≤ 72)) _)
  obtain ⟨T,R,hs,ht,hT,hR,hm,h₁,h₂⟩ := h₀.square hd hw.leftRim
  have he' := congrArg (tilt b) he
  simp only [map_sub,map_add,map_pow,map_mul,show tilt b (x K) = x K from subst_x _ _,
    show tilt b (C l) = C l from subst_C _ _ _] at he'
  obtain ⟨hu,hv⟩ := hw.bounds he'
  exact ⟨_,_,T,R,_,b,d,l,hw,he',hu,hv,by rwa [border_tilt],by rwa [border_tilt],
    by rwa [border_tilt],hs,ht,hT,hR,hm,h₁,h₂⟩

def core (T R : Plane K) := 8*T^3+12*(x K^17*(T*R))

structure Reduction (P Q T R U D E : Plane K) (f : Polynomial K) (a b d l J : K) : Prop
    extends Square P Q T R E f a b d l J where
  uRim : Rim 14 U d
  dRim : Rim 13 D d
  third : 8*Q-core T R = x K^34*U
  fourth : T*U-3*R^2 = x K^17*D
  relation : 16*P*D+8*R^3+x K^17*(8*R*D+U^2) =
    64*x K^21*E+64*x K^13*(C l*P)

namespace Square
variable (h : Square P Q T R E f a b d l J)
include h

theorem third_dvd : x K^34 ∣ 8*Q-core T R := by
  have hh := h.cubic
  have he : x K^(17*2) ∣ Q^2-P^3 := by
    rw [hh]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 17*2 ≤ 64)) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 17*2 ≤ 72)) _)
  obtain ⟨U,hu⟩ := CommonRow.tangent_dvd h.first h.second h.leading h.monic.ne_zero
    he ⟨R,by rw [h.sq,add_sub_cancel_left]⟩
  refine ⟨4*U,?_⟩
  unfold CommonRow.tangent at hu
  unfold core
  rw [h.sq] at hu
  linear_combination 4*hu

omit [CharZero K] in
theorem identity (hu : 8*Q-core T R = x K^34*U) :
    16*P*(T*U-3*R^2) =
      x K^17*(64*x K^21*E+64*x K^13*(C l*P)-8*R*T*U+16*R^3-x K^17*U^2) := by
  apply mul_left_cancel₀ (pow_ne_zero 34 (show x K ≠ 0 from X_ne_zero _))
  have he := h.cubic
  unfold core at hu
  rw [h.sq] at he ⊢
  linear_combination 64*he-(8*Q+(8*T^3+12*(x K^17*(T*R)))+x K^34*U)*hu

theorem reduce : ∃ U D, Reduction P Q T R U D E f a b d l J := by
  obtain ⟨U,hu⟩ := h.third_dvd
  have hU : Rim 14 U d := by
    have hh : Rim 48 (8*Q-core T R) d := (multiple h.rightRim 8).sub
      ((multiple (h.tRim.power 3) 8).add (multiple ((Rim.x_power 17 d).mul (h.tRim.mul h.rRim)) 12))
    rw [hu] at hh
    exact DoubleRim.unpad hh rfl
  have hi := h.identity hu
  have hn : border (16*P) ≠ 0 := by
    rw [map_mul,map_ofNat,h.first]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ h.monic.ne_zero)
  obtain ⟨D,hD⟩ := x_pow_cancel hn (show x K^17 ∣ _ from ⟨_,hi⟩)
  refine ⟨U,D,h,hU,?_,hu,hD,?_⟩
  · have hv : Rim 30 (T*U-3*R^2) d := (h.tRim.mul hU).sub (multiple (h.rRim.power 2) 3)
    rw [hD] at hv
    exact DoubleRim.unpad hv rfl
  rw [hD,mul_left_comm] at hi
  have hw := mul_left_cancel₀ (pow_ne_zero 17 (show x K ≠ 0 from X_ne_zero _)) hi
  linear_combination hw-8*R*hD

end Square

end J2.Mother26
