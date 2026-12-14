module

public import J2.TwoFortyFive.Finite
public import J2.TwoFortyFive.Collect

/-! # Putting the three fifth powers over a common scale -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyFive.Triple
open Polynomial GD.Double35

variable {K : Type*} [Field K] {f : Polynomial K} {x y z t J v w u : K}

def triple (x y z : K) := (X-C x)*((X-C y)*(X-C z))

theorem rotate (x y z : K) : triple x y z = triple y z x := by
  unfold triple
  ac_rfl

def scale (t x y z : K) := 3472875*(t^5*x*y*z)^4*((x-y)*(y-z)*(z-x))^8

theorem cycle (t x y z : K) : scale t x y z = scale t y z x := by
  unfold scale
  ac_rfl

theorem factor (h : f = triple (t*x) (t*y) (t*z)^2*X) :
    amplitude f 2 (t*x) = t^5*x*((x-y)*(x-z))^2 := by
  rw [triple,mul_pow,mul_assoc] at h
  rw [amplitude_factor h]
  simp only [eval_mul,eval_pow,eval_sub,eval_C,eval_X]
  ring

theorem at_node (h : f = triple (t*x) (t*y) (t*z)^2*X)
    (hv : Law J (amplitude f 2 (t*x)) v) :
    ∃ a, label a = 0 ∧ 1024*J^3*block a y z = scale t x y z*v^5 := by
  obtain ⟨a,ha,he⟩ := hv
  refine ⟨a,ha,?_⟩
  rw [factor h] at he
  unfold block scale
  rw [← neg_sub x z]
  generalize x-y = i, x-z = j, y-z = k at he ⊢
  linear_combination -(y*z)^4*k^8*he

theorem cancel [CharZero K] (h : f = triple (t*x) (t*y) (t*z)^2*X) (hj : J ≠ 0)
    (hv : Law J (amplitude f 2 (t*x)) v) (hw : Law J (amplitude f 2 (t*y)) w)
    (hu : Law J (amplitude f 2 (t*z)) u) (hs : v+w+u = 0) :
    ∃ a b c, label a = 0 ∧ label b = 0 ∧ label c = 0 ∧ obstruction x y z a b c = 0 := by
  obtain ⟨a,ha,h₁⟩ := at_node h hv
  rw [rotate] at h
  obtain ⟨b,hb,h₂⟩ := at_node h hw
  rw [rotate] at h
  obtain ⟨c,hc,h₃⟩ := at_node h hu
  rw [← cycle t x] at h₂
  rw [cycle t z] at h₃
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 5 (mul_ne_zero (by norm_num : (1024:K) ≠ 0) (pow_ne_zero 3 hj)))
  rw [obstruction,← GD.Triples.test_scale,h₁,h₂,h₃,GD.Triples.test_scale,
    GD.Triples.test_zero hs,mul_zero,mul_zero]

end J2.TwoFortyFive.Triple
