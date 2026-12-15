module

public import J2.LightEight.Station

/-! # First derivatives of all centered rows in the same oriented coordinate -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles DoubleSeven
open Residue hiding line

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z s h g d₀ d₁ ε : K}
variable {M T A B : K[X]} {m : K}
open Check (value)
variable {o l h' u' v' : K}

structure Rates (F G H : K[X]) (ε z d m p q : K) : Prop where
  first : d*m = ε*(derivative F).eval z
  second : d^2*p = ε*(derivative (var₂ F G)).eval z
  third : d^3*q = ε*(derivative (var₃ F G H)).eval z

private theorem unscale (hb : β ≠ 0) (he : ε*(derivative (C β*F)).eval z = β*d*m) :
    d*m = ε*(derivative F).eval z := by
  rw [derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C] at he
  apply mul_left_cancel₀ hb
  linear_combination -he

private theorem rates (v : Shape (C β*F) (C β^2*G) (C β^3*H) ε z (β*d) x y m p q a b c)
    (hb : β ≠ 0) : Rates F G H ε z d m p q := by
  refine ⟨unscale hb v.first.slope,unscale (pow_ne_zero 2 hb) ?_,unscale (pow_ne_zero 3 hb) ?_⟩
  · have he := v.second.slope
    rw [show var₂ (C β*F) (C β^2*G) = C (β^2)*var₂ F G by simp only [var₂,map_pow]; ring,
      mul_pow] at he
    exact he
  · have he := v.third.slope
    rw [show var₃ (C β*F) (C β^2*G) (C β^3*H) = C (β^3)*var₃ F G H by
        simp only [var₃,map_pow]; ring,mul_pow] at he
    exact he

variable [CharZero K]

private theorem fit (ε : K) (hd : d ≠ 0) (ha : F.eval z = a) :
    ∃ m b, Taylor ε z F a (d*m) (d*b) := by
  refine ⟨ε*(derivative F).eval z/d, (derivative (derivative F)).eval z/2/d,ha,
    (mul_div_cancel₀ _ hd).symm,?_⟩
  rw [mul_div_cancel₀ _ hd,mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0)]

private theorem shape (h : Endpoint F G H α J ε z d u ν x y) :
    ∃ m p q a b c, Shape F G H ε z d x y m p q a b c := by
  obtain ⟨m,a,hf⟩ := fit ε h.unit h.first
  obtain ⟨p,b,hg⟩ := fit ε (pow_ne_zero 2 h.unit)
    (show (var₂ F G).eval z = d^2*(x-1) by rw [var₂,eval_sub,eval_pow,h.second,h.first]; ring)
  obtain ⟨q,c,hh⟩ := fit ε (pow_ne_zero 3 h.unit)
    (show (var₃ F G H).eval z = d^3*(y-3*x+2) by
      simp only [var₃,eval_add,eval_sub,eval_mul,eval_pow,eval_ofNat,h.third,h.second,h.first]; ring)
  exact ⟨m,p,q,a,b,c,hf,hg,hh⟩

theorem Station.rates (h : Station M (C β*F) (C β^2*G) (C β^3*H) α J ε z (β*d) u ν x y)
    (e : EndPoint z ε) :
    ∃ m p q a, Rates F G H ε z d m p q ∧
      (11*x-21)*a = m-p+5*x-9 ∧ q = (2*x-3)*p+response₁ x y (m-p) a ∧
      ε*(derivative M).eval z = (13*a-7)*M.eval z := by
  obtain ⟨m,p,q,l,o,c,hv⟩ := shape h.point
  obtain ⟨u,w,a,b,ht,he⟩ := h.motion.flow
  have hr := (hv.scalar e h.point.unit ht).reduce (show m = m-p+p by ring)
  exact ⟨m,p,q,w/2,LightEight.rates hv (left_ne_zero_of_mul h.point.unit),hr.linear,hr.slope,he⟩

end J2.LightEight
