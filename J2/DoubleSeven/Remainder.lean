module

public import J2.DoubleSeven.Shear
public import J2.DoubleSeven.Clearing

/-! # Clearing the shear and the two finite denominator corrections -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

variable {K : Type*} [Field K] [CharZero K]
    {A B a b D E F G H W V : K[X]} {u w c m s J ε z : K}
    {P Q R Z S : Plane K} {i j k : ℕ}

open TwoTwentyEight

section
omit [CharZero K]

theorem den_two (e : EndPoint z ε) :
    line 7 2 (MvPolynomial.C ε*center z (den K)) = 21*X^9 := by
  have ht := e.weight.C_mul ε
  rw [e.denominator,← vertical_C,← map_mul] at ht ⊢
  rw [line_monomial (d := 7) ht,coeff_C_mul,add_comm 2,coeff_X_pow_mul,coeff_X_add_C_pow]
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [Nat.choose,map_ofNat]

private theorem two_product (P Q : Plane K) :
    coeffX (P*Q) 2 =
      border P*coeffX Q 2+coeffX P 1*coeffX Q 1+coeffX P 2*border Q := by
  simp [coeffX_mul,Finset.sum_range_succ]

theorem high_two (s : Site P Q Z m J) (hs : Bound (inward 1 2) S (-7))
    (hl : line 7 0 S = X^7) (hn : line 7 1 S = 7*C ε*X^8) (hd : line 7 2 S = 21*X^9)
    (hx : x K^8 ∣ S*Q-P*Z) :
    (line 14 0 P*line 14 2 Z+line 14 1 P*line 14 1 Z+line 14 2 P*line 14 0 Z-
      (X^7*line 21 2 Q+7*C ε*X^8*line 21 1 Q+21*X^9*line 21 0 Q)).natDegree ≤ 14 := by
  have hr := line_difference (s.p.mul s.z) (hs.mul s.q) ((dvd_neg.mpr hx).trans
    (by rw [neg_sub])) 2
  have hp : expandAt 28 (P*Z) = expandAt 14 P*expandAt 14 Z := s.p.reindex_mul s.z _
  have hq : expandAt 28 (S*Q) = expandAt 7 S*expandAt 21 Q := hs.reindex_mul s.q _
  simp only [TwoTwentyEight.line,hp,hq,coeffX_zero,two_product] at hr hl hn hd ⊢
  rwa [hl,hn,hd] at hr

theorem remainders (he : ε*ε = 1) (h₀ : (A*F-X^7*B).natDegree ≤ 12)
    (h₁ : (A*G+a*F-(X^7*b+7*C ε*X^8*B)).natDegree ≤ 13)
    (h₂ : (A*H+a*G+D*F-(X^7*E+7*C ε*X^8*b+21*X^9*B)).natDegree ≤ 14) (c : K) :
    Remainders A B (2*a) (2*b+C c*A) (4*D) (4*E+2*C c*a) F
      (firstRow ε c F G) (secondRow ε F G H) := by
  let r := A*F-X^7*B
  let s := A*G+a*F-(X^7*b+7*C ε*X^8*B)
  let t := A*H+a*G+D*F-(X^7*E+7*C ε*X^8*b+21*X^9*B)
  have hr : r.natDegree ≤ 12 := h₀
  have hs : s.natDegree ≤ 13 := h₁
  have ht : t.natDegree ≤ 14 := h₂
  refine ⟨h₀,?_,?_⟩
  · rw [show A*firstRow ε c F G+2*a*F-X^7*(2*b+C c*A) = 2*s-14*C ε*X*r by
      unfold s r firstRow; ring]
    compute_degree; omega
  have he' : C ε*C ε = 1 := by rw [← map_mul,he,map_one]
  rw [show A*secondRow ε F G H+2*a*firstRow ε c F G+4*D*F-X^7*(4*E+2*C c*a) =
    4*t-28*C ε*X*s+112*X^2*r by
      unfold s r t firstRow secondRow
      linear_combination -196*X^9*B*he']
  compute_degree; omega

theorem Clearing.high (t : Clearing P Q Z) (e : EndPoint z ε)
    (s : Site (center z P) (center z Q) (MvPolynomial.C ε*center z Z) m J) (c : K) :
    let U := center z P
    let V := center z Q
    let W := MvPolynomial.C ε*center z Z
    Remainders (line 14 0 U) (line 21 0 V) (2*line 14 1 U)
      (2*line 21 1 V+C c*line 14 0 U) (4*line 14 2 U)
      (4*line 21 2 V+2*C c*line 14 1 U) (line 14 0 W)
      (firstRow ε c (line 14 0 W) (line 14 1 W))
      (secondRow ε (line 14 0 W) (line 14 1 W) (line 14 2 W)) := by
  have hd := t.shift z
  rw [map_mul] at hd
  have hv : x K^8 ∣ MvPolynomial.C ε*center z (den K)*center z Q-
      center z P*(MvPolynomial.C ε*center z Z) := by
    rw [mul_assoc,mul_left_comm (center z P),← mul_sub]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨a,b⟩ := s.high (e.weight.C_mul ε) e.lines.1 e.lines.2 hv
  exact remainders e.sq a b (high_two s (e.weight.C_mul ε) e.lines.1 e.lines.2 (den_two e) hv) c

end

end J2.DoubleSeven
