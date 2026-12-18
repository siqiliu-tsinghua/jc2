module

public import J2.Fifteen378.Quintic
public import J2.EightCycles.Orbits

/-! # An explicit quadratic for the squared orbit amplitudes -/

@[expose] public section
noncomputable section
namespace J2.Fifteen378
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K]
    {a b t u v : K}

/-- The normalized orbit polynomial, its derivative, and the scaled inverse weight. -/
def model (x : K) := x^5+18*x^4+144*x^3+576*x^2+1080*x+432
def slope (x : K) := 5*x^4+72*x^3+432*x^2+1152*x+1080
def inverseWeight (x : K) := 3*x^2+28*x+108
def squareModel (y : K) := y^5-144*y^4+5328*y^3-56448*y^2-216000*y-221184

theorem eval_model (t x : K) : (quintic t).eval (t*x) = t^5*model x := by
  simp only [quintic,eval_add,eval_mul,eval_pow,eval_C,eval_X,model]
  ring

theorem eval_weight (t x : K) :
    EightCycles.weight (quintic t) (t*x) = t^14*(x^2*slope x^3) := by
  have hd : (derivative (quintic t)).eval (t*x) = t^4*slope x := by
    simp only [quintic,derivative_add,derivative_C_mul,derivative_X_pow,eval_add,
      eval_mul,eval_pow,eval_C,eval_X,slope]
    norm_num
    ring
  rw [EightCycles.weight,hd]
  ring

theorem inverse_weight {x : K} (h : model x = 0) :
    inverseWeight x*(x^2*slope x^3) = 5159780352 := by
  unfold inverseWeight slope
  unfold model at h
  linear_combination (375*x^11+12950*x^10+208080*x^9+2019744*x^8+12973104*x^7+
    56966112*x^6+170840448*x^5+339137280*x^4+413076672*x^3+256203648*x^2+
    29859840*x-11943936)*h

theorem square_root {x : K} (h : model x = 0) : squareModel (inverseWeight x) = 0 := by
  unfold squareModel inverseWeight
  unfold model at h
  linear_combination (243*x^5+6966*x^4+83376*x^3+529344*x^2+1789224*x+2620432)*h

private theorem recover {x : K} (h : model x = 0) :
    x*(9*inverseWeight x^2-72*inverseWeight x+136) +
      (-6*inverseWeight x^2+944*inverseWeight x+3024) = 0 := by
  unfold model at h
  unfold inverseWeight
  linear_combination 81*h

variable [CharZero K]

theorem inverse_injective (ha : model a = 0) (hb : model b = 0)
    (he : inverseWeight a = inverseWeight b) : a = b := by
  have h₁ := recover ha
  have h₂ := recover hb
  rw [he] at h₁
  let y := inverseWeight b
  have hn : 9*y^2-72*y+136 ≠ 0 := by
    intro hz
    have ht : -6*y^2+944*y+3024 = 0 := by linear_combination h₂-b*hz
    apply (by norm_num : (3104896:K) ≠ 0)
    linear_combination (6754-42*y)*hz+(723-63*y)*ht
  apply mul_right_cancel₀ hn
  linear_combination h₁-h₂

theorem transform {x : K} (hx : model x = 0) (ht : t ≠ 0)
    (hv : v^2*EightCycles.weight (quintic t) (t*x) = u) :
    v^2 = u/(5159780352*t^14)*inverseWeight x := by
  rw [eval_weight] at hv
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 14 ht))).mpr
  linear_combination inverseWeight x*hv-v^2*t^14*inverse_weight hx

end J2.Fifteen378
