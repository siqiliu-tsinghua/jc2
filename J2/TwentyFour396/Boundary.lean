module

public import J2.TwentyFour396.Root

/-! # Five quadratic bounds after translating the common centre

Here r n is the coefficient of εⁿ of the cubic root. The translation in
the terminal variable is v ε + l ε² + d ε³. For the fifth coefficient
the negative binomial coefficient contributes the term -v r₄. -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial

variable {K : Type*} [Field K] {r : ℕ → K[X]} {b d l v h a c : K} {s : Units3 K}

/-- Only the cubic coefficient of each translated expression is used.
The value and the second-order condition at -1 come from the zero site.
The latter eliminates the quadratic displacement of the reverse branches. -/
structure Boundary (r : ℕ → K[X]) (b h d l v : K) : Prop where
  center : (b-1)*d^2*(l+v) = l*((b-1)*(2*d*h-2*d*l-h*l)+(b+2)*v*h+(2*b-1)*h^2+
    ((r 1).coeff 1-2*(r 0).coeff 1)*h+
    ((r 0).coeff 2-(r 1).coeff 2+(r 2).coeff 2)+
    2*(l*(r 0).coeff 1+v*((r 1).coeff 1-(r 0).coeff 1))+3*v^2)
  zero : (r 0).coeff 1-(r 1).coeff 1+(r 2).coeff 1+3*(l+b*v)+(b-1)*h = 0
  one : (r 3).coeff 1+3*(d+(1+b)*l+b*v) = 0
  two : (r 3).coeff 2+2*(d*(r 0).coeff 1+l*(r 1).coeff 1+v*(r 2).coeff 1)+
    3*(2*v*l+v^2*(1+b)) = 0
  three : (r 3).coeff 3+d*(r 0).coeff 2+l*(r 1).coeff 2+v*(r 2).coeff 2+
    2*v*l*(r 0).coeff 1+v^2*(r 1).coeff 1+v^3 = 0
  four : (r 3).coeff 4 = 0
  five : (r 3).coeff 5-d*(r 0).coeff 4-l*(r 1).coeff 4-v*(r 2).coeff 4 = 0

namespace Units3

def second (s : Units3 K) (y : ℕ → K) (a : K) (i : ℕ) :=
  s.e2 1 i*y i+(10/3-(i:K))*a*y (i-1)

def third (s : Units3 K) (y : ℕ → K) (a c h : K) (i : ℕ) :=
  s.e3 1 i*y i+(s.mix 1 i*(10/3-(i:K))*a+((36/11-(i:K))*c-2/11*h))*y (i-1)

end Units3

structure Conditions (s : Units3 K) (y : ℕ → K) (a c h d l v : K) : Prop where
  center : (s.b-1)*d^2*(l+v) =
    l*((s.b-1)*(2*d*h-2*d*l-h*l)+(s.b+2)*v*h+(2*s.b-1)*h^2+
    (s.e1 1 1*y 1-2*y 1)*h+(y 2-s.e1 1 2*y 2+s.second y a 2)+
    2*(l*y 1+v*(s.e1 1 1*y 1-y 1))+3*v^2)
  zero : y 1-s.e1 1 1*y 1+s.second y a 1+3*(l+s.b*v)+(s.b-1)*h = 0
  one : s.third y a c h 1+3*(d+(1+s.b)*l+s.b*v) = 0
  two : s.third y a c h 2+2*(d*y 1+l*(s.e1 1 1*y 1)+v*s.second y a 1)+
    3*(2*v*l+v^2*(1+s.b)) = 0
  three : s.third y a c h 3+d*y 2+l*(s.e1 1 2*y 2)+v*s.second y a 2+
    2*v*l*y 1+v^2*(s.e1 1 1*y 1)+v^3 = 0
  four : s.third y a c h 4 = 0
  five : s.third y a c h 5-d*y 4-l*(s.e1 1 4*y 4)-v*s.second y a 4 = 0

variable [CharZero K]

private theorem correction_coeff (y : K[X]) (a : K) (i : ℕ) (hi : 0 < i) :
    (correction y a).coeff i = (10/3-(i:K))*a*y.coeff (i-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [correction,mul_assoc,coeff_C_mul,coeff_X_mul,coeff_sub,coeff_ofNat_mul,
    coeff_ofNat_mul,GD.radial_coeff,Nat.succ_sub_one,Nat.cast_succ]
  ring

theorem Lift.coefficients (g : Lift r s h a c) (i : ℕ) (hi : 0 < i) (hl : i < 6) :
    (r 1).coeff i = s.e1 1 i*(r 0).coeff i ∧
    (r 2).coeff i = s.second (r 0).coeff a i ∧
    (r 3).coeff i = s.third (r 0).coeff a c h i := by
  refine ⟨by rw [g.first.coeff hl,weight_coeff],
    by rw [g.second.coeff hl,coeff_add,weight_coeff,correction_coeff _ _ _ hi]; rfl,?_⟩
  have he := g.third.coeff hl
  rw [coeff_ofNat_mul,coeff_sub,coeff_sub,weight_coeff,weight_coeff,correction_coeff _ _ _ hi,
    motion] at he
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [coeff_X_mul,coeff_sub,sub_mul (25*C c) (2*C h),mul_assoc (25:K[X]),mul_assoc (2:K[X]),mul_assoc (11:K[X]),
    coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,coeff_ofNat_mul,coeff_C_mul,coeff_C_mul,
    coeff_C_mul,GD.radial_coeff,Nat.succ_sub_one,Nat.cast_succ] at he
  rw [Units3.third,Nat.succ_sub_one,Nat.cast_succ]
  linear_combination he/11

theorem Lift.conditions (g : Lift r s h a c) (e : Boundary r s.b h d l v) :
    Conditions s (r 0).coeff a c h d l v := by
  obtain ⟨i,j,k⟩ := g.coefficients 1 (by decide) (by decide)
  obtain ⟨u,w,x⟩ := g.coefficients 2 (by decide) (by decide)
  obtain ⟨y,z,t⟩ := g.coefficients 4 (by decide) (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Nat.cast_one] at i
    rw [Nat.cast_ofNat] at u
    rw [← i,← u,← w]
    exact e.center
  · rw [Nat.cast_one] at i
    rw [← i,← j]
    exact e.zero
  · rw [← k]; exact e.one
  · rw [Nat.cast_one] at i
    rw [← x,← i,← j]
    exact e.two
  · rw [Nat.cast_one] at i
    rw [Nat.cast_ofNat] at u
    rw [← (g.coefficients 3 (by decide) (by decide)).2.2,← u,← w,← i]
    exact e.three
  · rw [← t]; exact e.four
  · rw [Nat.cast_ofNat] at y
    rw [← (g.coefficients 5 (by decide) (by decide)).2.2,← y,← z]
    exact e.five

end J2.TwentyFour396
