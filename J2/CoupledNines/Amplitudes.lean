module

public import J2.CoupledNines.Spacing
public import J2.TwinNine.Response

/-! # The sixth-degree position constraint excludes opposite ninth-order contributions -/

@[expose] public section
noncomputable section
namespace J2.CoupledNines
open Polynomial Residue Poles Cluster
open CommonRow (Law)

variable {K : Type*} [Field K] {P Q H R T U V W : Plane K} {f g F G L S : K[X]}
    {u v w z a b c d p q x y t J : K} {i j k m n : ℕ}

variable [CharZero K]

open NineSides (ratio ratio_eq ratio_fifth)
omit [CharZero K] in
theorem ratio_thirteen (hu : u ≠ 0) (hv : v ≠ 0) (he : u^2+v^2 = -10*u*v) :
    ratio (u^13) (v^13) = -8763458109130 := by
  let r := ratio u v
  have hr : r = -10 := by
    unfold r ratio
    rw [div_eq_iff (mul_ne_zero hu hv)]
    linear_combination he
  calc
    _ = r^13-13*r^11+65*r^9-156*r^7+182*r^5-91*r^3+13*r := by
      unfold r ratio
      field_simp
      ring
    _ = _ := by rw [hr]; norm_num

/-- The opposite-angle law and the parent clock prescribe incompatible
power sums of the same ratio. -/
theorem conflict (hu : u ≠ 0) (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (he : u^2+v^2 = -10*u*v) (hp : a^5*v^13 = b^5*u^13)
    (ho : Eightfold.Angle.Opposite a b) : False := by
  have hh := ratio_eq (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    (pow_ne_zero _ hu) (pow_ne_zero _ hv) hp
  rw [ratio_fifth ha hb,ratio_thirteen hu hv he] at hh
  rcases mul_eq_zero.mp ho with h|h
  · simp [ratio,h] at hh
  have h₂ : (ratio a b)^2 = 972/343 := by
    unfold ratio
    field_simp
    linear_combination h
  rw [show (ratio a b)^4 = ((ratio a b)^2)^2 by ring,h₂] at hh
  have h₃ := congrArg (fun x : K => x^2) hh
  rw [mul_pow,h₂] at h₃
  norm_num at h₃

theorem separate {d t : K} (hJ : J ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (ht : t ≠ 0)
    (he : a^2+b^2 = -10*a*b)
    (h₁ : Eightfold.Angle.Law (3*J) (u*a^3*d) w)
    (h₂ : Eightfold.Angle.Law (3*J) (u*b^3*t) (-w))
    (hg : 455*d^5*(v*a^5) = -243*J*(u*a^3))
    (hh : 455*t^5*(v*b^5) = -243*J*(u*b^3)) : False := by
  have hc := h₁.opposite (mul_ne_zero (by norm_num) hJ) h₂
  refine conflict ha hb (mul_ne_zero (mul_ne_zero hu (pow_ne_zero _ ha)) hd)
    (mul_ne_zero (mul_ne_zero hu (pow_ne_zero _ hb)) ht) he ?_ hc
  have h' : d^5*a^2 = t^5*b^2 := by
    apply mul_left_cancel₀ (show 455*v*a^3*b^3 ≠ 0 by simp [ha,hb,hv])
    linear_combination b^3*hg-a^3*hh
  linear_combination u^5*a^13*b^13*h'

theorem approach : TwinNine.Approach 12 3 1 52 13 :=
  ⟨by decide,by decide,by decide +kernel,by decide +kernel⟩

omit [CharZero K] in
theorem Orders.amplitudes (h : Orders f b p q m n) (hm : m = 3*n)
    (hf : f ≠ 0) (hd : f.natDegree = m+m+n+n) :
    ∃ k : K, k ≠ 0 ∧ amplitude f m 0 = k*(-(p*q))^n ∧
      amplitude f m b = k*((b-p)*(b-q))^n := by
  have h' : Orders (GD.unitLeading f) b p q m n :=
    ⟨h.toPoints,(GD.unit_order hf _).trans h.zero,(GD.unit_order hf _).trans h.other,
      (GD.unit_order hf _).trans h.first,(GD.unit_order hf _).trans h.second⟩
  have hl := h'.factor (GD.unit_monic hf) ((GD.unit_degree hf).trans hd)
  have hg := leadingCoeff_ne_zero.mpr hf
  have he : f = (X*(X-C b))^m*((X-C p)*(X-C q))^n*C f.leadingCoeff := by
    rw [← hl,GD.unitLeading,mul_assoc,← map_mul,inv_mul_cancel₀ hg,map_one,mul_one]
  have h₀ : f = (X-C 0)^m*((X-C b)^m*((X-C p)*(X-C q))^n*C f.leadingCoeff) :=
    he.trans (by rw [mul_pow,map_zero,sub_zero]; ring)
  have h₁ : f = (X-C b)^m*(X^m*((X-C p)*(X-C q))^n*C f.leadingCoeff) :=
    he.trans (by rw [mul_pow]; ring)
  refine ⟨b^m*f.leadingCoeff,mul_ne_zero (pow_ne_zero m h.base) hg,?_⟩
  simp only [amplitude_factor h₀,amplitude_factor h₁,eval_mul,eval_pow,eval_X,eval_sub,eval_C,
    zero_sub,neg_mul_neg]
  constructor
  · rw [hm,pow_mul,pow_mul]
    ring
  ring

omit [CharZero K] in
theorem Orders.companion (h : Orders f b p q 9 3)
    (hl : Law 12 (2*3*12) 57 f i g) (hi : i < 57) (hn : i+4*n = 72) :
    Orders g b p q (3*n) n := by
  refine ⟨h.toPoints,?_,?_,?_,?_⟩
  · have h₀ := hl.orders hi 0
    rw [h.zero] at h₀
    omega
  · have h₁ := hl.orders hi b
    rw [h.other] at h₁
    omega
  · have h₁ := hl.orders hi p
    rw [h.first] at h₁
    omega
  · have h₁ := hl.orders hi q
    rw [h.second] at h₁
    omega

end J2.CoupledNines
