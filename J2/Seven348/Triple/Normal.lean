module

public import J2.Seven348.Triple.Denominator

/-! # Transport at the first, second and sixth entries of the quotient -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles
open scoped Classical

open TwoTwentyEight DoubleSeven
open Residue hiding line

variable {K : Type*} [Field K] {P Q Z S : Plane K} {T M L D E G H F U V A B a b : K[X]}
    {c d j e g h z w u m J ε : K} {s : Finset K} {n i k : ℕ}

structure Motion (F G H : K[X]) (u w a b : K) : Prop where
  g₀ : G.coeff 15 = 13*w*F.coeff 14
  g₁ : G.coeff 13 = 14*u*F.coeff 14+9*w*F.coeff 12
  g₅ : G.coeff 5 = -2*u*F.coeff 6-7*w*F.coeff 4
  h₀ : 6*H.coeff 16 = 48*w*G.coeff 15+18*b*F.coeff 14
  h₁ : 6*H.coeff 14 = 48*u*G.coeff 15+36*w*G.coeff 13+20*a*F.coeff 14+12*b*F.coeff 12
  h₅ : 6*H.coeff 6 = -12*w*G.coeff 5-4*a*F.coeff 6-12*b*F.coeff 4

set_option maxHeartbeats 600000 in
theorem read_motion (h : (tangent F G u w).natDegree ≤ 0)
    (t : (normal F G H V u w).natDegree ≤ 1) (hv : V.natDegree ≤ 3)
    (ho : ∀ k, k%2=1 → F.coeff k = 0) (hf : F.natDegree ≤ 14) (hg : G.natDegree ≤ 15) :
    Motion F G H u w (V.coeff 1) (V.coeff 3) := by
  have hr := read_raw h t hv ho
  have hc : V = C (V.coeff 0)+C (V.coeff 1)*X+C (V.coeff 2)*X^2+C (V.coeff 3)*X^3 := by
    simpa [Finset.sum_range_succ] using V.as_sum_range_C_mul_X_pow' (n := 4) (by omega)
  have hn := congrArg derivative hc
  norm_num [derivative_pow,derivative_mul,map_ofNat] at hn
  rw [normal,hn,hc] at t
  have hF := coeff_eq_zero_of_natDegree_lt (hf.trans_lt (by decide : 14 < 16))
  have hG := coeff_eq_zero_of_natDegree_lt (hg.trans_lt (by decide : 15 < 17))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have he := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 0 < 16))
    norm_num [tangent,add_mul,mul_assoc,coeff_X_pow_mul',shift_coeff,hF] at he
    linear_combination he
  · have he := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 0 < 14))
    norm_num [tangent,add_mul,mul_assoc,coeff_X_pow_mul',shift_coeff] at he
    linear_combination he
  · linear_combination hr.g₀
  · have he := coeff_eq_zero_of_natDegree_lt (t.trans_lt (by decide : 1 < 17))
    norm_num [add_mul,mul_assoc,coeff_X_pow_mul',shift_coeff,ho 15 rfl,ho 17 rfl,hF,hG] at he
    linear_combination he
  · have he := coeff_eq_zero_of_natDegree_lt (t.trans_lt (by decide : 1 < 15))
    norm_num [add_mul,mul_assoc,coeff_X_pow_mul',shift_coeff,ho 13 rfl,ho 15 rfl] at he
    linear_combination he
  linear_combination hr.h₀

theorem motion [CharZero K] (t : Cleared.Clearing P Q Z s n) (hz : z ∈ s)
    (p : Window z (nodes s) ε g h)
    (a : Site (center z P) (center z Q) (MvPolynomial.C (ε^7)⁻¹*center z Z) m J) :
    let W := MvPolynomial.C (ε^7)⁻¹*center z Z
    let F := line 14 0 W
    let G := line 14 1 W
    let H := line 14 2 W
    ∃ u w a b c : K, Motion F (firstRow g c F G) (rowTwo g h F G H) u w a b := by
  obtain ⟨u,w,c,hm⟩ := a.moves
  have v := site_variation a hm
  have r := clear_high t hz p a c
  obtain ⟨V,hv,hr⟩ := v.normal_bound r (line_le a.z 0)
  refine ⟨u,w,_,_,c,read_motion (v.tangent_bound r) hr hv (odd_zero a) (line_le a.z 0) ?_⟩
  have hf := line_le (d := 14) a.z 0
  have hg := line_le (d := 14) a.z 1
  simp only [TwoTwentyEight.line,coeffX_zero] at hf
  unfold firstRow
  compute_degree; omega

end J2.Seven348.Triple
