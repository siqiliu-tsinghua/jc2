module

public import J2.Triple364Axis.Sites

/-! # The four clock rows for two heavy positions and one simple position -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}

structure FourRows (s p c u v : K) : Prop where
  top : -3*c+9*s+7*u = 0
  next : -6*c*s-10*c*u-18*p+2*s*u+14*v = 0
  low : 15*c*p+c*s*u-17*c*v-11*p*u-5*s*v = 0
  last : 8*c*p*u+8*c*s*v-4*p*v = 0

omit [CharZero K] in
theorem reduced_four (hc : Clock 4 7 (X*F^4*B) (X*(F*B)*T) w) :
    (-3*F*B+9*X*derivative F*B-3*X*F*derivative B)*T -
      7*((X*(F*B))*derivative T) = C w := by
  apply mul_left_cancel₀ hc.nz
  have he := hc.eqn
  norm_num [derivative_mul,derivative_pow,map_ofNat] at he
  linear_combination he

def twice (s p : K) : K[X] := X^6-C s*X^3+C p

omit [CharZero K] in
theorem unfold_four {s p : K} (h : Clock 4 7 (X*twice s p^4*(X^3-C c))
    (X*(twice s p*(X^3-C c))*T) w) :
    42*(X^9*T)-C (15*s+51*c)*(X^6*T)+C (24*c*s-12*p)*(X^3*T)+C (3*c*p)*T -
    7*(X^10*derivative T-C (s+c)*(X^7*derivative T)+C (s*c+p)*(X^4*derivative T)-
      C (p*c)*(X^1*derivative T)) = C w := by
  have hh := reduced_four h
  unfold twice at hh
  simp only [derivative_add,derivative_C_mul,derivative_sub,derivative_pow,derivative_C] at hh
  simp only [map_mul,map_add,map_sub,map_ofNat]
  norm_num [map_ofNat] at hh
  linear_combination hh

set_option maxHeartbeats 750000 in
theorem rows_four {s p : K} (h : Clock 4 7 (X*twice s p^4*(X^3-C c))
    (X*(twice s p*(X^3-C c))*T) w) (hm : T.Monic) (hd : T.natDegree = 6) :
    FourRows s p c (T.coeff 3) (T.coeff 0) := by
  have hh := unfold_four h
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

theorem Setup.rows_four [IsAlgClosed K] (h : Setup P Q f L J) (s : Sites f L a b c) :
    ∃ u v, FourRows (a/c+b/c) (a/c*(b/c)) 1 u v := by
  obtain ⟨S,hS⟩ := h.clock
  obtain ⟨T,w,hm,hd,hc⟩ :=
    root_clock hS h.monic h.degree h.rad_degree (a := a) (b := b) (c := c) (by
      intro z hz
      simp only [IsRoot,s.shape,clusters,heavy,eval_mul,eval_pow,mul_eq_zero,
        pow_eq_zero_iff (by decide : 4 ≠ 0)] at hz ⊢
      tauto)
  rw [s.shape,show clusters a b c = heavy a b*(X^3-C c) from rfl,
    show heavy a b = twice (a+b) (a*b) by unfold heavy twice; rw [map_add,map_mul]; ring] at hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Triple364Axis.rows_four hc hm hd
  have hn := s.cn
  refine ⟨T.coeff 3/c,T.coeff 0/c^2,?_,?_,?_,?_⟩
  · field_simp; linear_combination h₁
  · field_simp; linear_combination h₂
  · field_simp; linear_combination h₃
  field_simp
  linear_combination h₄

end J2.Triple364Axis
