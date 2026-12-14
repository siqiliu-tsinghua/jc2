module

public import J2.Seventeen.Column
public import J2.GD.CubicVariation

/-! # Linear equations of the first two rows after the cubic substitution -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Residue GD

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}

namespace Site
variable (h : Site P Q f g s u J)
include h

theorem bracket : 2*border (ramify 34 P)*derivative (border (ramify 51 Q)) -
    3*derivative (border (ramify 34 P))*border (ramify 51 Q) = C (3*J) := by
  simpa only [Nat.cast_ofNat] using h.term.eqn

theorem source : localJac 2 3 (ramify 34 P) (ramify 51 Q) =
    x K^0*vertical (C (3*J)) := by
  have ht := inward_source h.p h.q h.equation
  norm_num [ramify] at ht ⊢
  exact ht

theorem first :
    let A := border (ramify 34 P)
    let B := border (ramify 51 Q)
    let a := row 34 1 P
    let b := row 51 1 Q
    a*derivative B-3*derivative a*B+2*A*derivative b-2*derivative A*b = 0 := by
  have hx := congrArg (fun U => coeffX U 1) h.source
  rw [coeffX_x_vertical] at hx
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hx
  norm_num [row] at hx ⊢
  linear_combination hx

theorem second (hz : row 34 1 P = 0) :
    let A := border (ramify 34 P)
    let B := border (ramify 51 Q)
    let a := row 34 2 P
    let b := row 51 2 Q
    (-3)*derivative a*B+2*A*derivative b-derivative A*b = 0 := by
  have hx := congrArg (fun U => coeffX U 2) h.source
  rw [coeffX_x_vertical] at hx
  unfold row at hz
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hx
  norm_num [row,hz] at hx ⊢
  linear_combination hx

variable [CharZero K]

theorem first_shape :
    let A := border (ramify 34 P)
    let B := border (ramify 51 Q)
    ∃ (W : K[X]) (c : K), W.natDegree ≤ 2 ∧
      2*row 34 1 P = 2*W*derivative A-derivative W*A ∧
      4*row 51 1 Q = 4*W*derivative B-3*derivative W*B-2*C c*A := by
  have he := consecutive_variation (m := 2)
    (A := border (ramify 34 P)) (B := border (ramify 51 Q))
    (a := row 34 1 P) (b := row 51 1 Q) (L := 3*J)
    (by rw [h.term.da]; decide) (by norm_num only; exact h.bracket)
    (mul_ne_zero (by norm_num) h.jn) (by norm_num only [one_mul]; exact h.first)
    (by rw [h.term.da]; exact row_le (d := 34) h.p 1)
  norm_num only at he
  exact he

theorem second_shape (hz : row 34 1 P = 0) :
    let A := border (ramify 34 P)
    let B := border (ramify 51 Q)
    ∃ (W : K[X]) (c : K), W.natDegree ≤ 3 ∧
      3*row 34 2 P = 3*W*derivative A-2*derivative W*A+C c ∧
      row 51 2 Q = W*derivative B-derivative W*B :=
  cubic_variation (by rw [h.term.da]; decide) (by rw [h.term.da,h.term.db])
    h.bracket (mul_ne_zero (by norm_num) h.jn) (h.second hz)
    (by rw [h.term.da]; exact row_le (d := 34) h.p 2)

end Site

end J2.Seventeen
