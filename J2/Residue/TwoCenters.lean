module

public import J2.Residue.CarryQuadratic

/-! # Cubic test for a pair of centres at slope 14/5 -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

namespace Cubic
variable {K : Type*} [Field K] {z w : K}

def line (z a : K) := y K-C z-C a*x K

/-- The first factor is tangent at z and the last factor is tangent at w.
A quadratic correction involving the distance z-w picks out the linear
coordinate at z, keeping the total degree at most three. -/
def multiplier (z w a b c : K) :=
  C ((z-w)^2)⁻¹ * ((line z a*line w c - C (b*(z-w))*x K^2)*line w c)

theorem bound (z w a b c : K) : Bound (dir 1 1) (multiplier z w a b c) 3 := by
  have ht (z a : K) : Bound (dir 1 1) (line z a) 1 :=
    ((bound_y _ _).sub ((bound_C _ _).mono (by decide))).sub ((bound_x _ _).C_mul _)
  exact ((((ht z a).mul (ht w c)).sub (((bound_x K (dir 1 1)).pow 2).C_mul _)).mul
    (ht w c)).C_mul _

theorem selected (hn : z ≠ w) (a b c : K) (T : Plane K) :
    ∃ W, test 14 5 z a (zoom 14 5 (C b+x K*T)) (multiplier z w a b c) =
      x K^14*W ∧ border W = Polynomial.X := by
  let f := test 14 5 z a (zoom 14 5 (C b+x K*T))
  let U := y K+x K*zoom 14 5 T
  let S := x K^9*y K+C a+x K^5*zoom 14 5 (C b+x K*T)-C c
  have hl : f (line z a) = x K^10*C b + x K^14*U := by
    simp only [f,test,line,U,zoom,map_sub,map_add,map_mul,subst_y,subst_x,subst_C]
    ring
  have hr : f (line w c) = C (z-w)+x K^5*S := by
    simp only [f,test,line,S,map_sub,map_mul,subst_y,subst_x,subst_C]
    ring
  refine ⟨C ((z-w)^2)⁻¹*((x K*C b*S + U*(C (z-w)+x K^5*S))*(C (z-w)+x K^5*S)),?_,?_⟩
  · change f _ = _
    rw [multiplier,map_mul,map_mul,map_sub,map_mul,hl,hr,map_mul,map_pow]
    have hC (v : K) : f (C v) = C v := subst_C _ _ _
    rw [hC,hC,show f (x K) = x K^5 from subst_x _ _,map_mul]
    ring
  · simp only [map_mul,map_add,map_pow,border_C,border_x,zero_pow (by decide : 5 ≠ 0),zero_mul,
      add_zero,zero_add,U,border_y]
    rw [mul_assoc Polynomial.X,← sq,← map_pow,mul_left_comm,← map_mul,
      inv_mul_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hn)),map_one,mul_one]

theorem other (z w a b c : K) (T : Plane K) :
    x K^15 ∣ test 14 5 w c (zoom 14 5 T) (multiplier z w a b c) := by
  let f := test 14 5 w c (zoom 14 5 T)
  let S := x K^4*y K+zoom 14 5 T
  have hr : f (line w c) = x K^10*S := by
    simp only [f,test,line,S,map_sub,map_mul,subst_y,subst_x,subst_C]
    ring
  change _ ∣ f _
  rw [multiplier,map_mul,map_mul,map_sub,map_mul,hr,map_mul,map_pow,
    show f (x K) = x K^5 from subst_x _ _]
  refine ⟨f (C ((z-w)^2)⁻¹)*(x K^5*(f (line z a)*S-f (C (b*(z-w))))*S),?_⟩
  ring

end Cubic

end J2.Residue
