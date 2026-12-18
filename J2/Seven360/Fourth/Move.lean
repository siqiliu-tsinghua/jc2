module

public import J2.Seven360.Fourth.Jet

/-! # The first transport equation at both sites -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


set_option maxHeartbeats 600000 in
theorem high (t : Grid P Q Z s) (hz : z ∈ s)
    (p : EndSite (nodes s) z ε g)
    (a : Site (center z P) (center z Q) (MvPolynomial.C (ε^7)⁻¹*center z Z) d J) (c : K) :
    let U := center z P
    let V := center z Q
    let W := MvPolynomial.C (ε^7)⁻¹*center z Z
    Remainders (TwoTwentyEight.line 14 0 U) (TwoTwentyEight.line 21 0 V)
      (2*TwoTwentyEight.line 14 1 U) (2*TwoTwentyEight.line 21 1 V+C c*TwoTwentyEight.line 14 0 U)
      (4*TwoTwentyEight.line 14 2 U) (4*TwoTwentyEight.line 21 2 V+2*C c*TwoTwentyEight.line 14 1 U)
      (TwoTwentyEight.line 14 0 W)
      (firstRow g c (TwoTwentyEight.line 14 0 W) (TwoTwentyEight.line 14 1 W))
      (rowTwo g 0 (TwoTwentyEight.line 14 0 W) (TwoTwentyEight.line 14 1 W)
        (TwoTwentyEight.line 14 2 W)) := by
  have hd := t.shift z
  rw [map_mul] at hd
  have hv : x K^8 ∣ MvPolynomial.C (ε^7)⁻¹*center z (Seven348.Cleared.den s)*center z Q-
      center z P*(MvPolynomial.C (ε^7)⁻¹*center z Z) := by
    rw [mul_assoc,mul_left_comm (center z P),← mul_sub]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨h₀,h₁,h₂⟩ := p.layers hz
  have hs := (den_weight hz).C_mul (ε^7)⁻¹
  obtain ⟨hA,hB⟩ := a.high hs h₀ h₁ hv
  have hh := high_two (h := (0:K)) a hs h₀ h₁ h₂ hv
  exact remainders (h := (0:K)) hA hB hh c

theorem tangent_row [CharZero K] (t : Grid P Q Z s) (hz : z ∈ s)
    (p : EndSite (nodes s) z ε g)
    (a : Site (center z P) (center z Q) (MvPolynomial.C (ε^7)⁻¹*center z Z) d J) :
    let W := MvPolynomial.C (ε^7)⁻¹*center z Z
    let F := TwoTwentyEight.line 14 0 W
    let G := TwoTwentyEight.line 14 1 W
    ∃ u w c, (tangent F (firstRow g c F G) u w).natDegree ≤ 0 := by
  obtain ⟨u,w,c,hc⟩ := a.moves
  exact ⟨u,w,c,(site_variation a hc).tangent_bound (high t hz p a c)⟩

theorem response (h : (tangent F G u w).natDegree ≤ 0) (hf : F.natDegree ≤ 14) :
    G.coeff 15 = 13*w*F.coeff 14 ∧
    G.coeff 5 = -2*u*F.coeff 6-7*w*F.coeff 4 ∧
    G.coeff 3 = -6*u*F.coeff 4-11*w*F.coeff 2 ∧
    G.coeff 1 = -10*u*F.coeff 2-15*w*F.coeff 0 := by
  have hF := coeff_eq_zero_of_natDegree_lt (hf.trans_lt (by decide : 14 < 16))
  have e₀ := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 0 < 16))
  have e₁ := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 0 < 6))
  have e₂ := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 0 < 4))
  have e₃ := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 0 < 2))
  norm_num [tangent,add_mul,mul_assoc,coeff_X_pow_mul',shift_coeff,hF] at e₀ e₁ e₂ e₃
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination e₀
  · linear_combination e₁
  · linear_combination e₂
  linear_combination e₃

end Fourth

end J2.Seven360
