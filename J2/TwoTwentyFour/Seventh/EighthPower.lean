module

public import J2.TwoTwentyFour.Seventh.Linear

/-! # The eighth-power equation and its missing next coefficient -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Seventh
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {h R u T : Polynomial K} {n α β κ δ : K}

omit [CharZero K] in
theorem next (a b : K) :
    ((C a*X+C b)^8).coeff 7 = 8*a^7*b := by
  rw [add_pow]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,coeff_add,
    ← map_natCast (C : K →+* Polynomial K),mul_pow,
    ← map_pow,coeff_mul_C,coeff_C_mul,coeff_X_pow]
  norm_num [Nat.choose]
  ring

def rest (R D : Polynomial K) (n α β : K) :=
  -672*R^3*D^2 - 128*D^3 - 128*C n*C α*R^5 - 64*C n*C α*R^2*D +
   8*(C n*C α)^2*R + 16*(C n)^2*C β*R^3 + 8*(C n)^2*C β*D + (C n)^4*R^2

namespace System

omit [CharZero K] in
theorem identity (g : System h R u T n α β κ δ) :
    let D := C n*u-2*R^3
    R*((C n)^3*(C κ*X^8+C δ)+640*R^8+1152*R^5*D) = rest R D n α β := by
  dsimp only
  rw [← g.third]
  unfold rest last
  linear_combination 8*(C n)^3*u*g.second +
    8*(C n)^2*R*(C n*h+C α-6*R*u)*g.first

theorem small (g : System h R u T n α β κ δ) :
    ((C n)^3*(C κ*X^8+C δ)+640*R^8+1152*R^5*(C n*u-2*R^3)).natDegree ≤ 4 := by
  have hr := g.exact_degrees.1
  have hn : R ≠ 0 := fun e => by rw [e,natDegree_zero] at hr; contradiction
  apply degree_cancel hn hr
  rw [g.identity]
  generalize he : C n*u-2*R^3 = D
  have hd := he ▸ g.cubic
  unfold rest
  compute_degree
  omega

theorem eighth (g : System h R u T n α β κ δ) :
    ∃ a : K, a ≠ 0 ∧ R = C a*X ∧
      (C n)^3*(C κ*X^8+C δ)+640*R^8 = (C n)^3*C δ := by
  have hr := g.exact_degrees.1
  have hd := g.cubic
  let L := (C n)^3*(C κ*X^8+C δ)+640*R^8
  have hl : L.natDegree ≤ 6 := by
    have he := (natDegree_sub_le (L+1152*R^5*(C n*u-2*R^3)) (1152*R^5*(C n*u-2*R^3))).trans
      (max_le_max g.small (natDegree_mul_le.trans (Nat.add_le_add
        (show (1152*R^5).natDegree ≤ 5 by compute_degree; omega) hd)))
    rw [add_sub_cancel_right] at he
    exact he
  have ha : R.coeff 1 ≠ 0 := by
    rw [← hr,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun he => by rw [he,natDegree_zero] at hr; contradiction)
  have h₇ := coeff_eq_zero_of_natDegree_lt (show L.natDegree < 7 by omega)
  have he := eq_X_add_C_of_natDegree_le_one hr.le
  have hz : R.coeff 0 = 0 := by
    unfold L at h₇
    rw [he,← map_ofNat C 640,← map_pow,coeff_add,coeff_C_mul,coeff_C_mul,next,
      coeff_add,coeff_C_mul_X_pow,coeff_C] at h₇
    norm_num [ha] at h₇
    exact h₇
  rw [hz,map_zero,add_zero] at he
  refine ⟨_,ha,he,?_⟩
  have h₈ := coeff_eq_zero_of_natDegree_lt (show L.natDegree < 8 by omega)
  unfold L at h₈
  rw [he,mul_pow,← map_ofNat C 640,← map_pow,← map_pow,coeff_add,coeff_C_mul,
    coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_C_mul,coeff_C_mul_X_pow] at h₈
  norm_num at h₈
  have hl' := congrArg C h₈
  simp only [map_add,map_mul,map_pow,map_ofNat,map_zero] at hl'
  rw [he,mul_pow]
  linear_combination X^8*hl'

theorem impossible (g : System h R u T n α β κ δ) : False := by
  obtain ⟨a,ha,he,h₈⟩ := g.eighth
  have ht := g.small
  rw [h₈] at ht
  have hz : C n*u-2*R^3 = 0 := by
    by_contra hn
    have hu := (natDegree_sub_le _ ((C n)^3*C δ)).trans (max_le_max ht
      (show ((C n)^3*C δ).natDegree ≤ 0 by compute_degree))
    rw [add_sub_cancel_left,mul_assoc,← map_ofNat C 1152,natDegree_C_mul (by norm_num),
      natDegree_mul (pow_ne_zero _ (show R ≠ 0 by rw [he]; simp [ha])) hn,
      natDegree_pow,g.exact_degrees.1] at hu
    omega
  have hh := g.identity
  dsimp only at hh
  rw [h₈,hz,he] at hh
  have hf :
      C (a*n^3*δ) * X =
        C (-128*n*α*a^5)*X^5 + C (8*(n*α)^2*a)*X +
        C (16*n^2*β*a^3)*X^3 + C (n^4*a^2)*X^2 := by
    unfold rest at hh
    simp only [map_mul,map_pow,map_neg,map_ofNat]
    linear_combination hh
  have hv := congrArg (fun p => coeff p 2) hf
  simp only [coeff_add,coeff_C_mul,coeff_X,coeff_X_pow] at hv
  norm_num [ha,g.nz] at hv

end System

end J2.TwoTwentyFour.Seventh
