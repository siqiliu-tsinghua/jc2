module

public import J2.PureSevens.Base

/-! # The first three clock rows constrain the two sevenfold amplitudes -/

@[expose] public section
noncomputable section
namespace J2.PureSevens
open Polynomial

variable {K : Type*} [Field K] {P Q U V T W H : Plane K} {f g F G L S : K[X]}
    {u v w z a b c d p q x y t e J : K} {i j k m n : ℕ}

variable [CharZero K]

def balance (F G H S : K[X]) :=
  17*derivative F*G*H*S-3*F*derivative G*H*S-13*F*G*derivative H*S-
    18*F*G*H*derivative S

omit [CharZero K] in
theorem reduce {H : K[X]} (h : Clock 5 18 (G^3*H*F^7) (G*H*F*(C u*S)) 1) :
    C u*balance F G H S = 1 := by
  apply mul_left_cancel₀ h.nz
  have he := h.eqn
  norm_num [derivative_mul,derivative_pow,map_ofNat] at he
  unfold balance
  linear_combination he

omit [CharZero K] in
theorem explicit (a b d e : K) :
    balance ((X-C a)*(X-C b)) X (X-C d) (X-C e) =
      C (-13*d-18*e+17*(a+b))*X^3+
      C (31*d*e-4*d*(a+b)+e*(a+b)-34*(a*b))*X^2+
      C (-14*d*e*(a+b)+21*d*(a*b)+16*e*(a*b))*X^1+C (-3*d*e*(a*b)) := by
  simp only [balance,derivative_mul,derivative_C,derivative_X,
    map_add,map_mul,map_sub,map_neg,map_ofNat]
  ring

theorem Base.conditions (h : Base f a b d) (hc : Clock 5 18 f g 1)
    (hf : f.Monic) (hd : f.natDegree = 18) : ∃ e : K, Conditions a b d e := by
  obtain ⟨e,s,hs,he⟩ := h.clock hc hd
  rw [he,h.factor hf hd] at hc
  have ht := reduce hc
  rw [explicit] at ht
  refine ⟨e,?_⟩
  constructor
  · have := congrArg (fun f : K[X] => f.coeff 3) ht
    simp only [coeff_add,coeff_X_pow,coeff_C_mul,coeff_C,coeff_one] at this
    simpa [hs] using this
  · have := congrArg (fun f : K[X] => f.coeff 2) ht
    simp only [coeff_add,coeff_X_pow,coeff_C_mul,coeff_C,coeff_one] at this
    simpa [hs] using this
  have := congrArg (fun f : K[X] => f.coeff 1) ht
  simp only [coeff_add,coeff_X_pow,coeff_C_mul,coeff_C,coeff_one] at this
  simpa [hs] using this

theorem Base.ratio (h : Base f a b d) (hc : Clock 5 18 f g 1)
    (hf : f.Monic) (hd : f.natDegree = 18) :
    ∃ z, target z = 0 ∧
      (amplitude f 7 a)^3*(-amplitude f 7 b)^3*z =
        ((amplitude f 7 a)^3)^2+((-amplitude f 7 b)^3)^2 := by
  obtain ⟨e,he⟩ := h.conditions hc hf hd
  exact constraint he h.base (h.amplitudes hf hd).1 (h.amplitudes hf hd).2

end J2.PureSevens
