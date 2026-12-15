module

public import J2.ElevenFive.Reflect

/-! # The six finite constraints from the reversed system -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial GD

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


def slope (f : K[X]) := 12*f-GD.radial f

def phi (f p : K[X]) (c d : K) :=
  7*(p+C c*X*slope f)^2-6*C c*X*f*(2*p+C c*X*slope f)+6*C d*X*f*slope f

def balance (f p Z : K[X]) (c d : K) :=
  phi f p c d - 3*(21*f*Z-theta 3 1 f Z)

structure Packet (f p N Z W : K[X]) (c d : K) : Prop where
  df : f.natDegree ≤ 11
  dp : p.natDegree ≤ 12
  unit : p.coeff 0 ≠ 0
  dn : N.natDegree ≤ 25
  dz : Z.natDegree ≤ 13
  dw : W.natDegree ≤ 26
  first : -theta 7 3 f N = 7*(X^25*p)
  center : X^25*Z + f*W = (N+2*C c*X^26)*p + C c^2*X^27*slope f
  low : X^8 ∣ balance f p Z c d

theorem rev_slope (ha : A.natDegree ≤ 12) :
    reflect 11 (derivative A) = slope (reflect 12 A) := by
  have hd : (derivative A).natDegree ≤ 11 := (natDegree_derivative_le _).trans (by omega)
  have hx := reflect_radial ha
  rw [GD.radial,show 12 = 1+11 by decide,reflect_mul _ _ natDegree_X.le hd,reflect_one_X,
    one_mul] at hx
  simpa [slope] using hx

theorem rev_variance (ha : A.natDegree = 12) (hp : p.natDegree ≤ 12) (c d : K) :
    reflect 27 (X^2*variance A p c d) = phi (reflect 12 A) (reflect 12 p) c d := by
  have hd : (derivative A).natDegree ≤ 11 := (natDegree_derivative_le _).trans (by omega)
  have ht := (scalar_le c hd).trans (by decide : 11 ≤ 12)
  have hu := sum_le hp ht
  have hv := sum_le (scalar_le 2 hp) ht
  have hc : reflect 12 (C c*derivative A) = C c*(X*slope (reflect 12 A)) := by
    rw [reflect_C_mul,rev_raise hd 1,rev_slope ha.le,pow_one]
  have he : X^2*variance A p c d =
      C 7*(X^3*((p+C c*derivative A)*(p+C c*derivative A))) -
      C (6*c)*(X^2*(A*(C 2*p+C c*derivative A))) + C (6*d)*(X^3*(A*derivative A)) := by
    simp only [map_mul,map_ofNat,variance]
    ring
  rw [he,reflect_add,reflect_sub,reflect_C_mul,reflect_C_mul,reflect_C_mul,
    rev_monomial (prod_le hu hu) (by decide : 3 ≤ 3),
    rev_monomial (prod_le ha.le hv) (by decide : 2 ≤ 3),
    rev_monomial (prod_le ha.le hd) (by decide : 3 ≤ 4),
    reflect_mul _ _ hu hu,reflect_mul _ _ ha.le hv,reflect_mul _ _ ha.le hd,
    reflect_add,reflect_add,hc,reflect_C_mul,rev_slope ha.le]
  norm_num [phi,map_ofNat]
  ring

theorem Flow.reverse {W : K[X]} (h : Flow A p N Z W c d) (ha : X ∣ A) :
    Packet (reflect 12 A) (reflect 12 p) (reflect 28 N) (reflect 15 Z) (reflect 28 W) c d := by
  have hd := h.da.le
  refine ⟨rev_degree hd (by rw [pow_one]; exact ha : X^1 ∣ A),
    natDegree_reflect_le.trans (max_le le_rfl h.dp),?_,rev_degree h.dn h.yn,
    rev_degree h.dz h.yz,rev_degree h.dw h.yw,?_,?_,?_⟩
  · rw [coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero]
    exact h.top
  · rw [← reflect_theta hd h.dn (by decide : 7*12 = 3*28),h.first,← map_ofNat C (n := 7),
      reflect_C_mul,rev_monomial h.dp (by decide : 3 ≤ 28)]
  · have he := congrArg (reflect 40) h.center
    have ht := (scalar_le (2*c) (natDegree_X_pow (R := K) 2).le).trans (by decide : 2 ≤ 28)
    have hl : (derivative A).natDegree ≤ 11 := (natDegree_derivative_le _).trans (by omega)
    rw [show 2*C c = C (2*c) by simp [map_ofNat],← map_pow,mul_assoc (C (c^2)),
      reflect_add,reflect_add,rev_raise h.dz 25,reflect_mul _ _ hd h.dw,
      reflect_mul _ _ (sum_le h.dn ht) h.dp,reflect_add,reflect_C_mul_X_pow,revAt_le (by decide),
      reflect_C_mul,rev_monomial hl (by decide : 2 ≤ 29),rev_slope hd] at he
    simpa only [map_mul,map_ofNat,map_pow,mul_assoc] using he
  · have he : X^8 ∣ reflect 27 (X^2*variance A p c d - 3*theta 3 1 A Z) := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      rw [coeff_reflect,revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (h.low.trans_lt (by omega))
    rw [reflect_sub,rev_variance h.da h.dp,← map_ofNat C (n := 3),reflect_C_mul,
      rev_theta hd h.dz] at he
    norm_num [map_ofNat] at he
    exact he

end J2.ElevenFive
