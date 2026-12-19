module

public import J2.ThreeEightyFour.FourAngle

/-! # Solving the high coefficients of the 12/16 corner without a scale choice -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.FourOrbit
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H U V R : Plane K} {z w a b c d J : K} {f : K[X]} {i j n : ℕ}
    {p t q s h l v u e f₁ g k m r δ : K}

/-- Write the lower corner as a cube plus a term starting four places lower. -/
def raw (p t q d : K) := cornerA (3*p) (3*p^2+t) (p^3+q) d

def next (p t q d : K) := cornerB (4*p) (6*p^2+4*t/3)
  (4*p^3+4*(q+p*t)/3) (p^4+4*(q*p+d)/3+2*t^2/9) (4*q*t/9+4*d*p/3-4*p*t^2/9)

def fixed (p t a b : K) := raw p t (t*(p+a)) (t*(p*a+b*t))
def upperForm (p t a b : K) := next p t (t*(p+a)) (t*(p*a+b*t))

structure Config (p t a b : K) : Prop where
  nz : t ≠ 0
  circle : 9*a^2+18*b*t-2*t = 0
  line : p = (9*b-3)*(a-p)
  cross : 36*(27*b^2-9*b+1)*(a-p)^2 = t*(54*b^2-36*b+5)

variable [CharZero K]

theorem Angle.top (hA : Angle (3*p) (3*p^2+t) (p^3+q) d e f₁ g h l J) :
    e = 4*p ∧ f₁ = 6*p^2+4*t/3 ∧ g = 4*p^3+4*(q+p*t)/3 ∧
    h = p^4+4*(q*p+d)/3+2*t^2/9 ∧ l = 4*q*t/9+4*d*p/3-4*p*t^2/9 := by
  have h₁ : e = 4*p := by linear_combination -hA.h1/24
  subst e
  have h₂ : f₁ = 6*p^2+4*t/3 := by linear_combination -hA.h2/48
  subst f₁
  have h₃ : g = 4*p^3+4*(q+p*t)/3 := by linear_combination -hA.h3/72
  subst g
  have h₄ : h = p^4+4*(q*p+d)/3+2*t^2/9 := by linear_combination -hA.h4/96
  subst h
  exact ⟨rfl,rfl,rfl,rfl,by linear_combination -hA.h5/120⟩

theorem Angle.scale (hA : Angle (3*p) (3*p^2+t) (p^3+q) d e f₁ g h l J) (hJ : J ≠ 0) :
    t ≠ 0 := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hA.top
  intro ht
  subst t
  have hq : q^2 = 0 := by linear_combination hA.h6/32
  have he := eq_zero_of_pow_eq_zero hq
  subst q
  have hd : d^2 = 0 := by linear_combination 3*hA.h8/128
  have hm := eq_zero_of_pow_eq_zero hd
  exact hJ (by rw [← hA.h9,hm]; ring)

theorem Angle.config (hA : Angle (3*p) (3*p^2+t) (p^3+t*(p+a)) (t*(p*a+b*t)) e f₁ g h l J)
    (hJ : J ≠ 0) : Config p t a b := by
  have ht := hA.scale hJ
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hA.top
  have h₁ : 9*a^2+18*b*t-2*t = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination 9*hA.h6/32
  have h₂ : p = (9*b-3)*(a-p) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ht)
    linear_combination t^2*p*h₁-27*hA.h7/224
  refine ⟨ht,h₁,h₂,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 ht)
  linear_combination -81*hA.h8/64 + (15*p^2+5*t)*t^2*h₁/2 +
    3*t^3*(-72*a*b+72*b*p-17*p)*h₂/2

theorem Angle.param (hA : Angle a b c d e f₁ g h l J) (hJ : J ≠ 0) :
    ∃ p t v z : K, Config p t v z ∧ cornerA a b c d = fixed p t v z ∧
      cornerB e f₁ g h l = upperForm p t v z := by
  let p := a/3
  let t := b-3*p^2
  let q := c-p^3
  have ha : 3*p = a := by unfold p; ring
  have hb : 3*p^2+t = b := add_sub_cancel _ _
  have hc : p^3+q = c := add_sub_cancel _ _
  have h₁ : Angle (3*p) (3*p^2+t) (p^3+q) d e f₁ g h l J := by rwa [ha,hb,hc]
  have ht := h₁.scale hJ
  let v := q/t-p
  let z := (d/t-p*v)/t
  have hv : t*(p+v) = q := by unfold v; rw [add_sub_cancel,mul_div_cancel₀ _ ht]
  have hz : t*(p*v+z*t) = d := by
    unfold z
    rw [div_mul_cancel₀ _ ht,add_sub_cancel,mul_div_cancel₀ _ ht]
  have h₂ : Angle (3*p) (3*p^2+t) (p^3+t*(p+v)) (t*(p*v+z*t)) e f₁ g h l J := by
    rwa [hv,hz]
  refine ⟨p,t,v,z,h₂.config hJ,?_,?_⟩
  · rw [fixed,raw,hv,hz,ha,hb,hc]
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h₂.top
  rfl

theorem parameters (hp : Table P 3) (hq : Table Q 4) (hd : d ≠ 0) (ha : a ≠ 0)
    (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3) :
    ∃ p t v z : K, Config p t v z ∧ border P = fixed p t v z ∧
      border Q = upperForm p t v z := by
  have he := base_row hj
  rw [hp.left_shape,hq.right_shape] at he
  obtain ⟨p,t,v,z,hg,h₁,h₂⟩ := (read_angle he).param (mul_ne_zero hd (pow_ne_zero 3 ha))
  exact ⟨p,t,v,z,hg,hp.left_shape.trans h₁,hq.right_shape.trans h₂⟩

end J2.ThreeEightyFour.FourOrbit
