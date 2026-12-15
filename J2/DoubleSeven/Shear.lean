module

public import J2.DoubleSeven.Variation

/-! # Second angular row and removal of the output shear -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

variable {K : Type*} [Field K] [CharZero K]
    {A B a b D E F G H W V : K[X]} {u w c m s J ε z : K}
    {P Q R Z S : Plane K} {i j k : ℕ}

open TwoTwentyEight

omit [CharZero K] in
theorem site_two (s : Site P Q Z m J) :
    let A := line 14 0 P
    let B := line 21 0 Q
    let a := line 14 1 P
    let b := line 21 1 Q
    let D := line 14 2 P
    let E := line 21 2 Q
    (-3)*derivative D*B+2*A*derivative E-derivative A*E+a*derivative b-2*derivative a*b = 0 := by
  have he : localJac 2 3 (expandAt 14 P) (expandAt 21 Q) = x K^0*vertical (C (2*J)) := by
    have ht := inward_source s.p s.q s.source
    norm_num at ht ⊢
    exact ht
  have hx := congrArg (fun U => coeffX U 2) he
  rw [coeffX_x_vertical] at hx
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hx
  norm_num [line] at hx ⊢
  linear_combination hx

omit [CharZero K] in
theorem site_variation (s : Site P Q Z m J)
    (h : Move (line 14 0 P) (line 21 0 Q) (line 14 1 P) (line 21 1 Q) u w c) :
    Variation (line 14 0 P) (line 21 0 Q) (2*line 14 1 P)
      (2*line 21 1 Q+C c*line 14 0 P) (4*line 14 2 P)
      (4*line 21 2 Q+2*C c*line 14 1 P) u w J := by
  have hd : (line 21 0 Q).natDegree = 21 := by
    refine le_antisymm (line_le s.q _) (le_natDegree_of_ne_zero ?_)
    rw [line_entry s.q (k := 0) rfl,s.right]
    exact pow_ne_zero _ s.mn
  obtain ⟨h₀,h₁⟩ := s.equations
  have h₂ := site_two s
  dsimp only at h₂
  refine ⟨s.degree,hd,?_,?_,h₀,s.jn,?_,?_,?_,?_⟩
  · have := line_le (d := 14) s.p 1
    compute_degree; exact this
  · have := line_le (d := 14) s.p 2
    compute_degree; exact this
  · linear_combination 2*h.first
  · linear_combination h.second
  · simp only [derivative_add,derivative_mul,derivative_C,derivative_ofNat,zero_mul,zero_add]
    linear_combination 2*h₁
  · simp only [derivative_add,derivative_mul,derivative_C,derivative_ofNat,zero_mul,zero_add]
    linear_combination 4*h₂

/-- Removing the clearing factor and the scalar shear from the first
and second radial rows of the quotient. -/
def firstRow (ε c : K) (F G : K[X]) : K[X] := 2*G-14*C ε*X*F+C c*X^7

def secondRow (ε : K) (F G H : K[X]) : K[X] := 4*H-28*C ε*X*G+112*X^2*F

structure Remainders (A B a b D E F G H : K[X]) : Prop where
  zero : (A*F-X^7*B).natDegree ≤ 12
  one : (A*G+a*F-X^7*b).natDegree ≤ 13
  two : (A*H+a*G+D*F-X^7*E).natDegree ≤ 14

end J2.DoubleSeven
