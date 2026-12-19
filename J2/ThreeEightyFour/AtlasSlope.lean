module

public import J2.ThreeEightyFour.AtlasLadder

/-! # Leading coefficient of the second remainder -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial

variable {K : Type*} [Field K] {A D L f U V H e Z w c g R : K[X]} {p q m n : ℕ} {d t : K}

variable [CharP K p]

theorem Ladder.equation (h : Ladder q U V H e Z w c g R d t) :
    8*e^2*H+e*(-8*g*w*C t+8*R*w-16*R*C t+c*C d)-w*C t+c*R-27*U = 0 := by
  have hs := folded h.toPivot h.divide h.uu
  rwa [show w-g*c = C t by rw [h.ww,add_sub_cancel_left]] at hs

/-- The extra condition at infinity for the degree-seven quotient. -/
theorem Ladder.slope (h : Ladder 7 U V H e Z w c g R d t) (hp : 40 < p) :
    4*e.coeff 1*(R.coeff 1-g.coeff 1*t) = 81*(g.coeff 1)^2 := by
  have du : U.natDegree = 4 := h.du
  have dv : V.natDegree = 5 := h.dv
  have dh : H.natDegree ≤ 2 := h.dh
  have dz : Z.natDegree ≤ 3 := h.dz
  have dr : R.natDegree ≤ 1 := h.dr
  have dw : w.natDegree = 2 := h.dw
  have dc : c.natDegree = 1 := h.dc
  have de := h.de
  have dg := h.dg
  let P := 27*U-32*H*e^2
  have dp : P.natDegree ≤ 3 := by
    by_cases np : P = 0
    · simp [np]
    have nx := h.highest rfl
    have hh : (U^2*P).natDegree ≤ 11 := by
      rw [show U^2*P = (27*U^3-32*H*V^2)+32*H*Z*(V+e*U) by
        dsimp only [P]
        linear_combination 32*H*(V+e*U)*h.first]
      exact (natDegree_add_le ..).trans (max_le nx (by compute_degree; omega))
    have nu := ne_zero_of_natDegree_gt (show 0 < U.natDegree by omega)
    rw [natDegree_mul (pow_ne_zero 2 nu) np,natDegree_pow] at hh
    omega
  let T := 4*(e*(R-g*C t))-81*g^2
  have dt : T.natDegree ≤ 1 := by
    by_cases nt : T = 0
    · simp [nt]
    have hs : 8*w*T = P+81*(16*g*R+C d)-4*(e*(-16*R*C t+c*C d)-w*C t+c*R) := by
      dsimp only [T,P]
      linear_combination 4*h.equation + 81*h.uu
    have hh : (8*w*T).natDegree ≤ 3 := by
      rw [hs]
      exact (natDegree_sub_le ..).trans (max_le
        ((natDegree_add_le ..).trans (max_le dp (by compute_degree; omega)))
        (by compute_degree; omega))
    have n8 : (8:K[X]) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using
        (Blocks.scalar (K := K) (n := 8) (by decide) (by omega : 8 < p))
    have nw := ne_zero_of_natDegree_gt (show 0 < w.natDegree by omega)
    rw [natDegree_mul (mul_ne_zero n8 nw) nt,natDegree_mul n8 nw,natDegree_ofNat] at hh
    omega
  have hh := coeff_eq_zero_of_natDegree_lt (show T.natDegree < 1+1 by omega)
  have db : (R-g*C t).natDegree ≤ 1 := by compute_degree; omega
  dsimp only [T] at hh
  rw [coeff_sub,coeff_ofNat_mul,coeff_mul_add_eq_of_natDegree_le de.le db,
    coeff_sub,coeff_mul_C,coeff_ofNat_mul,pow_two,coeff_mul_add_eq_of_natDegree_le dg.le dg.le,
    sub_eq_zero] at hh
  rw [mul_assoc,pow_two]
  exact hh

end J2.ThreeEightyFour.Atlas
