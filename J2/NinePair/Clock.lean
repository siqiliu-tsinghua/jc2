module

public import J2.NinePair.Input

/-! # The primitive quartic relating the two positions -/

@[expose] public section
noncomputable section
namespace J2.NinePair
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H R U V : Plane K} {a b z v u J t : K}
    {f g L A B T : K[X]} {m n i j d : ℕ}
open scoped Classical
variable [CharZero K]

private theorem rows {s p : K} (hd : g.natDegree = 3)
    (h : 42*(X^2*g)-20*(C s*(X*g))-2*(C p*g) -
      14*(X^3*derivative g-C s*(X^2*derivative g)+C p*(X*derivative g)) = 1) :
    5*s^4-42*p*s^2+98*p^2 = 0 := by
  have h₀ := congrArg (fun F : K[X] => F.coeff 0) h
  have h₁ := congrArg (fun F : K[X] => F.coeff 1) h
  have h₂ := congrArg (fun F : K[X] => F.coeff 2) h
  have h₃ := congrArg (fun F : K[X] => F.coeff 3) h
  have h₄ := congrArg (fun F : K[X] => F.coeff 4) h
  have hz : g.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',
    coeff_X_mul,coeff_derivative,hz,coeff_one] at h₀ h₁ h₂ h₃ h₄
  have hn : g.coeff 0 ≠ 0 := by intro he; simp [he] at h₀
  apply mul_right_cancel₀ hn
  linear_combination (16*p*(30*p*(2*p*h₄+s*h₃)+(28*p+8*s^2)*h₂) +
    (672*p*s-48*s^3)*h₁)/192

private theorem quartic (hd : g.natDegree = 3)
    (hc : Clock 4 14 (X^3*(X-C a)^9*(X-C b)^9) (X*(X-C a)*(X-C b)*g) 1) :
    5*(a+b)^4-42*(a*b)*(a+b)^2+98*(a*b)^2 = 0 := by
  apply rows hd
  apply mul_left_cancel₀ hc.nz
  have hh := hc.eqn
  norm_num [derivative_mul,derivative_pow,map_ofNat] at hh
  simp only [map_add,map_mul]
  linear_combination hh

theorem Pair.position (h : Pair a b J v) :
    5*a^4-22*a^3*b+44*a^2*b^2-22*a*b^3+5*b^4 = 0 := by
  obtain ⟨S,hc⟩ := h.clock
  have ht (t : K) (ht : (X^3*(X-C a)^9*(X-C b)^9).IsRoot t) :
      1 ≤ S.rootMultiplicity t := (rootMultiplicity_pos hc.nonzero).mpr (hc.at_root ht).1
  obtain ⟨G,he⟩ := three_dvd hc.nonzero h.left h.right h.apart
    (ht 0 (by simp [IsRoot])) (ht a (by simp [IsRoot])) (ht b (by simp [IsRoot]))
  rw [pow_one,pow_one,pow_one] at he
  have hm := (monic_X.mul (monic_X_sub_C a)).mul (monic_X_sub_C b)
  have hd : S.natDegree = 3+G.natDegree := by
    have hn := hc.nonzero
    rw [he] at hn
    rw [he,natDegree_mul hm.ne_zero (right_ne_zero_of_mul hn),
      (monic_X.mul (monic_X_sub_C a)).natDegree_mul (monic_X_sub_C b),
      monic_X.natDegree_mul (monic_X_sub_C a)]
    simp
  have hf : (X^3*(X-C a)^9*(X-C b)^9).natDegree = 21 := by
    rw [((monic_X_pow 3).mul ((monic_X_sub_C a).pow 9)).natDegree_mul
      ((monic_X_sub_C b).pow 9),(monic_X_pow 3).natDegree_mul ((monic_X_sub_C a).pow 9)]
    simp
  have hg := hc.degree (by rw [hf]; decide) (by omega)
  rw [hf] at hg
  rw [he] at hc
  linear_combination quartic (by omega) hc

end J2.NinePair
