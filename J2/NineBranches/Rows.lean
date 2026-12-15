module

public import J2.Univariate.Orders
public import J2.Poles.Face
public import J2.Twin.Rows
public import J2.TwoRoots.Bracket

/-! # The first two rows at the eightfold orbit with a simple fixed point -/

@[expose] public section
noncomputable section
namespace J2.NineBranches
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K} {f A B T S R : K[X]} {J z b : K}

theorem rows (h : Face 3 4 3 19 9 P Q f J) (hz : f.rootMultiplicity 0 = 1) :
    let A := coeffX P 1
    3*coeffX Q 1 = 4*f*A ∧
      f^2 ∣ 32*derivative f*A^2-12*f*A*derivative A-3*C J := by
  have he : localJac 9 12 P Q = x K^2*vertical (C J) := by
    rw [vertical_C,mul_comm]
    exact h.equation
  have h₁ := congrArg (coeffX · 1) he
  have h₂ := congrArg (coeffX · 2) he
  rw [coeffX_x_vertical] at h₁ h₂
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial,Nat.reduceSub,coeffX_zero,h.first,h.second] at h₁ h₂
  norm_num [derivative_pow,map_ofNat] at h₁ h₂
  dsimp only
  generalize coeffX P 1 = A, coeffX Q 1 = B, coeffX P 2 = U, coeffX Q 2 = V at *
  have hr : RowRel 3 11 f (3*B-4*f*A) := by
    unfold RowRel
    norm_num [derivative_mul,map_ofNat]
    apply mul_left_cancel₀ (pow_ne_zero 2 h.monic.ne_zero)
    linear_combination h₁
  have hb : 3*B = 4*f*A := by
    by_contra hn
    have := hr.orders (by decide) h.monic.ne_zero (sub_ne_zero.mpr hn)
      (by rw [h.degree]; decide) 0
    omega
  refine ⟨hb,-27*f*derivative V-84*U*f*derivative f+90*V*derivative f+36*derivative U*f^2,?_⟩
  have hd := congrArg derivative hb
  norm_num [derivative_mul,map_ofNat] at hd
  linear_combination 3*h₂-8*A*hd+11*derivative A*hb

end J2.NineBranches
