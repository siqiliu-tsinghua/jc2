module

public import J2.Twelve400.ElevenAffine
public import J2.GD.Positive.Orbit

/-! # Nonvanishing of the first weighted coefficient on the elevenfold cover -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

variable [CharZero K]

private theorem read_root (he : 6*(2*f*derivative W-11*derivative f*W) = 9*C J)
    (hw : f^2 ∣ W+2*p^2) (hz : f.eval z = 0) :
    132*(derivative f).eval z*(p.eval z)^2 = 9*J ∧
    36*(derivative f).eval z*p.eval z*(derivative p).eval z +
      22*(derivative (derivative f)).eval z*(p.eval z)^2 = 0 := by
  obtain ⟨R,hr⟩ := hw
  have h₁ := congrArg (eval z) hr
  have h₂ := congrArg (eval z) (congrArg (derivative (R := K)) hr)
  have h₃ := congrArg (eval z) he
  have h₄ := congrArg (eval z) (congrArg (derivative (R := K)) he)
  norm_num [derivative_mul,derivative_pow,hz] at h₁ h₂ h₃ h₄
  constructor
  · linear_combination h₃ + 66*(derivative f).eval z*h₁
  · linear_combination h₄ + 11*(derivative (derivative f)).eval z*h₁ +
      9*(derivative f).eval z*h₂

private theorem conflict (hf : f = X*(X^11-C d)) (hn : d ≠ 0) (hj : J ≠ 0)
    (hz : z^11 = d) (he : 6*(2*f*derivative W-11*derivative f*W) = 9*C J)
    (hw : f^2 ∣ W+2*(C a+C b*X^11)^2) : False := by
  have h₀ := (read_root (z := 0) he hw (by simp [hf])).1
  obtain ⟨h₁,h₂⟩ := read_root (z := z) he hw (by simp [hf,hz])
  have df : derivative f = 12*X^11-C d := by
    rw [hf,derivative_mul,derivative_X,map_sub,derivative_pow,derivative_C]
    norm_num [map_ofNat]
    ring
  have df' : derivative (derivative f) = 132*X^10 := by
    rw [df,map_sub,derivative_mul,derivative_ofNat,derivative_pow,derivative_C]
    norm_num [map_ofNat]
    ring
  rw [df'] at h₂
  norm_num [df,derivative_mul,derivative_pow,hz] at h₀ h₁ h₂
  have h₃ : a+b*d ≠ 0 := by
    intro hx
    rw [hx] at h₁
    apply hj
    linear_combination -h₁/9
  have h₄ : 2*a+5*b*d = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hn h₃)
    rw [mul_zero]
    have hh := congrArg (z * ·) h₂
    ring_nf at hh
    rw [hz] at hh
    linear_combination hh/1452
  have hh : a^2+11*(a+b*d)^2 = 0 := by
    apply mul_left_cancel₀ hn
    rw [mul_zero]
    linear_combination (h₁-h₀)/132
  apply h₃
  apply eq_zero_of_pow_eq_zero (n := 2)
  linear_combination 9*hh/124 + (3*a+5*(a+b*d))*h₄/124

theorem eleven_signal [IsAlgClosed K] (h : Poles.Face 3 4 4 26 12 P Q f J)
    (ho : Orbits f l 11 1) (hl : l.natDegree = 1)
    (hg : Grid P 18 11 (-(18*36:ℤ))) (hv : AtIndex P (y K*Q) 36 256 1 0) : False := by
  have h₁ : l.coeff 1 = 1 := by
    have hm := h.monic
    rw [ho.split,pow_one] at hm
    rw [← hl,coeff_natDegree]
    have he := hm.leadingCoeff
    rw [leadingCoeff_mul,leadingCoeff_X,one_mul,leadingCoeff_expand (by decide : 0 < 11)] at he
    exact he
  let d := -l.eval 0
  have hd : d ≠ 0 := neg_ne_zero.mpr ho.nz
  have hf : f = X*(X^11-C d) := by
    rw [ho.split,pow_one]
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hl.le,h₁,map_one,one_mul,
      coeff_zero_eq_eval_zero,map_add,expand_X,expand_C]
    rw [show d = -l.eval 0 from rfl,map_neg,sub_neg_eq_add]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq d (by decide : 0 < 11)
  obtain ⟨a,b,R,hr⟩ := eleven_affine h ho.order_zero hf hg hv
  obtain ⟨W,he,T,ht⟩ := second h ho.order_zero
  apply conflict (W := W) (a := a) (b := b) hf hd h.jn hz he
  refine ⟨T-2*R*(coeffX P 1+(C a+C b*X^11)),?_⟩
  linear_combination ht-2*(coeffX P 1+(C a+C b*X^11))*hr

end J2.Twelve400
