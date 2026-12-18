module

public import J2.Triple364Axis.Rows
public import J2.GD.Jet.Clock

/-! # The degree 28 clock after removing its ten simple factors -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}

def clusters (a b c : K) : K[X] := (X^3-C a)*(X^3-C b)*(X^3-C c)
def cubic (s p r : K) : K[X] := X^9+C s*X^6+C p*X^3+C r

omit [CharZero K] in
theorem clusters_cubic (a b c : K) :
    clusters a b c = cubic (-(a+b)-c) (a*b+(a+b)*c) (-(a*b)*c) := by
  simp only [clusters,cubic,map_neg,map_add,map_sub,map_mul]
  ring

omit [CharZero K] in
theorem reduced (hc : Clock 4 7 (X*F^3) (X*F*T) w) :
    (-3*F+5*X*derivative F)*T - 7*((X*F)*derivative T) = C w := by
  apply mul_left_cancel₀ hc.nz
  have he := hc.eqn
  norm_num [derivative_mul,derivative_pow,map_ofNat] at he
  linear_combination he

omit [CharZero K] in
theorem unfold_clock {s p r : K} (h : Clock 4 7 (X*cubic s p r^3) (X*cubic s p r*T) w) :
    42*(X^9*T)+C (27*s)*(X^6*T)+C (12*p)*(X^3*T)-C (3*r)*T -
    7*(X^10*derivative T+C s*(X^7*derivative T)+C p*(X^4*derivative T)+
      C r*(X^1*derivative T)) = C w := by
  have hh := reduced h
  unfold cubic at hh
  simp only [derivative_add,derivative_C_mul,derivative_pow,derivative_C] at hh
  simp only [map_mul,map_ofNat]
  norm_num [map_ofNat] at hh
  linear_combination hh

set_option maxHeartbeats 750000 in
theorem read_clock {s p r : K} (h : Clock 4 7 (X*cubic s p r^3) (X*cubic s p r*T) w)
    (hm : T.Monic) (hd : T.natDegree = 6) :
    Rows s p r (T.coeff 3) (T.coeff 0) := by
  have hh := unfold_clock h
  have ht : T.coeff 6 = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
  have hz (n) (hn : 6 < n) : T.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)
  have h₁ := congrArg (fun p => coeff p 12) hh
  have h₂ := congrArg (fun p => coeff p 9) hh
  have h₃ := congrArg (fun p => coeff p 6) hh
  have h₄ := congrArg (fun p => coeff p 3) hh
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',coeff_derivative,
    coeff_C] at h₁ h₂ h₃ h₄
  norm_num [ht,hz 9 (by decide),hz 12 (by decide)] at h₁ h₂ h₃ h₄
  exact ⟨by linear_combination h₁/3,by linear_combination h₂/3,
    by linear_combination h₃/3,by linear_combination h₄/3⟩

end J2.Triple364Axis
