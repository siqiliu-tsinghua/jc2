module

public import J2.Residue.TwoCenters

/-! # A quintic weight isolating the second moment at one of two triples -/

@[expose] public section
noncomputable section
namespace J2.Residue.QuinticPair
open MvPolynomial

variable {K : Type*} [Field K] {z w : K}

/-- The quadratic factor follows the first arc through order two.
At the other arc the final linear factor supplies an extra two orders. -/
def weight (z w a b c : K) :=
  C ((z-w)^3)⁻¹ * ((Cubic.line z a*Cubic.line w c - C (b*(z-w))*x K^2)^2*Cubic.line w c)

theorem bound (z w a b c : K) : Bound (dir 1 1) (weight z w a b c) 5 := by
  have ht (z a : K) : Bound (dir 1 1) (Cubic.line z a) 1 :=
    ((bound_y _ _).sub ((bound_C _ _).mono (by decide))).sub ((bound_x _ _).C_mul _)
  exact (((((ht z a).mul (ht w c)).sub (((bound_x K (dir 1 1)).pow 2).C_mul _)).pow 2).mul
    (ht w c)).C_mul _

theorem selected (hn : z ≠ w) (a b c : K) (T : Plane K) :
    ∃ W, test 5 2 z a (zoom 5 2 (C b+x K*T)) (weight z w a b c) =
      x K^10*W ∧ border W = Polynomial.X^2 := by
  let f := test 5 2 z a (zoom 5 2 (C b+x K*T))
  let U := y K+x K*zoom 5 2 T
  let S := x K^3*y K+C a+x K^2*zoom 5 2 (C b+x K*T)-C c
  have hl : f (Cubic.line z a) = x K^4*C b + x K^5*U := by
    simp only [f,test,Cubic.line,U,zoom,map_sub,map_add,map_mul,subst_y,subst_x,subst_C]
    ring
  have hr : f (Cubic.line w c) = C (z-w)+x K^2*S := by
    simp only [f,test,Cubic.line,S,zoom,map_sub,map_add,map_mul,subst_y,subst_x,subst_C]
    ring
  let D := x K*C b*S + U*(C (z-w)+x K^2*S)
  have hC (v : K) : f (C v) = C v := subst_C _ _ _
  have hq : f (Cubic.line z a*Cubic.line w c - C (b*(z-w))*x K^2) = x K^5*D := by
    rw [map_sub,map_mul,hl,hr,map_mul,hC,map_pow,show f (x K) = x K^2 from subst_x _ _,map_mul]
    unfold D
    ring
  refine ⟨C ((z-w)^3)⁻¹*(D^2*(C (z-w)+x K^2*S)),?_,?_⟩
  · change f _ = _
    rw [weight,map_mul,hC,map_mul,map_pow,hq,hr]
    ring
  · have hd : border D = Polynomial.X*Polynomial.C (z-w) := by simp [D,U]
    have hn' := pow_ne_zero 3 (sub_ne_zero.mpr hn)
    rw [map_mul,map_mul,map_pow,hd,border_C,map_add,border_C,map_mul,map_pow,border_x,
      zero_pow (by decide),zero_mul,add_zero,mul_pow,mul_assoc,← pow_succ,← map_pow,mul_left_comm,
      ← map_mul,inv_mul_cancel₀ hn',map_one,mul_one]

theorem other (z w a b c : K) (T : Plane K) :
    x K^12 ∣ test 5 2 w c (zoom 5 2 T) (weight z w a b c) := by
  let f := test 5 2 w c (zoom 5 2 T)
  let S := x K*y K+zoom 5 2 T
  have hr : f (Cubic.line w c) = x K^4*S := by
    simp only [f,test,Cubic.line,S,map_sub,map_mul,subst_y,subst_x,subst_C]
    ring
  change _ ∣ f _
  rw [weight,map_mul,map_mul,map_pow,map_sub,map_mul,hr,map_mul,map_pow,
    show f (x K) = x K^2 from subst_x _ _]
  refine ⟨f (C ((z-w)^3)⁻¹)*((f (Cubic.line z a)*S-f (C (b*(z-w))))^2*S),?_⟩
  ring

end J2.Residue.QuinticPair
