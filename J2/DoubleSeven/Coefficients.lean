module

public import J2.DoubleSeven.Transport

/-! # Six scalar equations in the low coefficients of the angular rows -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

variable {K : Type*} [Field K] [CharZero K]
    {A B a b D E F G H W V : K[X]} {u w c m s J ε z : K}
    {P Q R Z S : Plane K} {i j k : ℕ}

open TwoTwentyEight

structure Raw (F G H : K[X]) (u w a b : K) : Prop where
  g₀ : G.coeff 5+2*u*F.coeff 6+7*w*F.coeff 4 = 0
  g₁ : G.coeff 3+6*u*F.coeff 4+11*w*F.coeff 2 = 0
  g₂ : G.coeff 1+10*u*F.coeff 2+15*w*F.coeff 0 = 0
  h₀ : 6*H.coeff 6+12*w*G.coeff 5+4*a*F.coeff 6+12*b*F.coeff 4 = 0
  h₁ : 6*H.coeff 4+12*u*G.coeff 5+24*w*G.coeff 3+10*a*F.coeff 4+18*b*F.coeff 2 = 0
  h₂ : 6*H.coeff 2+24*u*G.coeff 3+36*w*G.coeff 1+16*a*F.coeff 2+24*b*F.coeff 0 = 0

omit [CharZero K] in
theorem odd_zero (s : Site P Q Z m J) (k : ℕ) (hk : k%2 = 1) :
    (line 14 0 Z).coeff k = 0 := by
  rw [line_coeff s.z,entry_zoom_zero _ (by decide : 0 < 2) (by unfold Nat.ModEq; rw [one_mul,hk]; decide)]

set_option maxHeartbeats 600000 in
omit [CharZero K] in
theorem read_raw (h : (tangent F G u w).natDegree ≤ 0)
    (t : (normal F G H V u w).natDegree ≤ 1) (hv : V.natDegree ≤ 3)
    (ho : ∀ k, k%2=1 → F.coeff k = 0) :
    Raw F G H u w (V.coeff 1) (V.coeff 3) := by
  have hc : V = C (V.coeff 0)+C (V.coeff 1)*X+C (V.coeff 2)*X^2+C (V.coeff 3)*X^3 := by
    simpa [Finset.sum_range_succ] using V.as_sum_range_C_mul_X_pow' (n := 4) (by omega)
  have hn := congrArg derivative hc
  norm_num [derivative_pow,derivative_mul,map_ofNat] at hn
  rw [normal,hn,hc] at t
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have he := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 0 < 6))
    norm_num [tangent,add_mul,mul_assoc,coeff_X_pow_mul',shift_coeff] at he
    linear_combination he
  · have he := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 0 < 4))
    norm_num [tangent,add_mul,mul_assoc,coeff_X_pow_mul',shift_coeff] at he
    linear_combination he
  · have he := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 0 < 2))
    norm_num [tangent,add_mul,mul_assoc,coeff_X_pow_mul',shift_coeff] at he
    linear_combination he
  · have he := coeff_eq_zero_of_natDegree_lt (t.trans_lt (by decide : 1 < 7))
    norm_num [add_mul,mul_assoc,coeff_X_pow_mul',shift_coeff,
      ho 5 rfl,ho 7 rfl] at he
    linear_combination he
  · have he := coeff_eq_zero_of_natDegree_lt (t.trans_lt (by decide : 1 < 5))
    norm_num [add_mul,mul_assoc,coeff_X_pow_mul',shift_coeff,
      ho 3 rfl,ho 5 rfl] at he
    linear_combination he
  · have he := coeff_eq_zero_of_natDegree_lt (t.trans_lt (by decide : 1 < 3))
    norm_num [add_mul,mul_assoc,coeff_X_pow_mul',shift_coeff,
      ho 1 rfl,ho 3 rfl] at he
    linear_combination he

theorem Clearing.raw (t : Clearing P Q Z) (e : EndPoint z ε)
    (s : Site (center z P) (center z Q) (MvPolynomial.C ε*center z Z) m J) :
    let W := MvPolynomial.C ε*center z Z
    let F := line 14 0 W
    let G := line 14 1 W
    let H := line 14 2 W
    ∃ u w a b c : K, Raw F (firstRow ε c F G) (secondRow ε F G H) u w a b := by
  obtain ⟨u,w,c,h⟩ := s.moves
  have v := site_variation s h
  have r := t.high e s c
  obtain ⟨V,hv,hr⟩ := v.normal_bound r (line_le s.z 0)
  exact ⟨u,w,_,_,c,read_raw (v.tangent_bound r) hr hv (odd_zero s)⟩

end J2.DoubleSeven
