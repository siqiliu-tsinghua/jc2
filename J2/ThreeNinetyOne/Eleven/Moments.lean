module

public import J2.ThreeNinetyOne.Eleven.Layers

/-! # The second, third and fourth centered coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]}

def quartic (f a p t s : K[X]) :=
  along f*y K^4 + along a*y K^3 + along p*y K^2 + along t*y K^1 + along s*y K^0

theorem quartic_eq (h : Bound (axis 1) A 4) :
    A = quartic (slice A 4) (slice A 3) (slice A 2) (slice A 1) (slice A 0) := by
  apply slice_ext
  intro j
  simp only [quartic,slice_add,slice_along_term]
  by_cases hj : j ≤ 4
  · interval_cases j <;> simp
  rw [h.slice_zero (by omega)]
  split_ifs <;> first | omega | simp

theorem quartic_move (b : K[X]) :
    subst (x K) (y K+along b) (quartic f a p t s) =
      quartic f (a+4*f*b) (p+3*a*b+6*f*b^2) (t+2*p*b+3*a*b^2+4*f*b^3)
        (s+t*b+p*b^2+a*b^3+f*b^4) := by
  simp only [quartic,map_add,map_mul,map_pow,map_ofNat,subst_y,J2.Light.subst_along_arc]
  unfold along
  ring

theorem Light.factor (h : Light n A b) (hl : i+6*j ≤ n) :
    X^i ∣ slice (subst (x K) (y K+along b) A) j := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [slice_coeff]
  by_contra hn
  have hi := h _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at hi
  omega

def variance (f a p : K[X]) := 8*f*p-3*a^2
def third (f a p t : K[X]) := 8*f^2*t-4*f*a*p+a^3
def fourth (f a p t s : K[X]) := 256*f^3*s-64*f^2*a*t+16*f*a^2*p-3*a^4

theorem centered (h : Light 24 (quartic f a p t s) b) :
    X^12 ∣ variance f a p ∧ X^18 ∣ third f a p t ∧ X^24 ∣ fourth f a p t s ∧
      X^6 ∣ a+4*f*b := by
  have h₁ := h.factor (i:=6) (j:=3) (by decide)
  have h₂ := h.factor (i:=12) (j:=2) (by decide)
  have h₃ := h.factor (i:=18) (j:=1) (by decide)
  have h₄ := h.factor (i:=24) (j:=0) (by decide)
  rw [quartic_move] at h₁ h₂ h₃ h₄
  simp only [quartic,slice_add,slice_along_term] at h₁ h₂ h₃ h₄
  norm_num at h₁ h₂ h₃ h₄
  refine ⟨?_,?_,?_,h₁⟩
  · rw [show variance f a p = variance f (a+4*f*b) (p+3*a*b+6*f*b^2) by unfold variance; ring]
    unfold variance
    exact dvd_sub (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right
      (by rw [show X^12 = ((X:K[X])^6)^2 by ring]; exact pow_dvd_pow_of_dvd h₁ _) _)
  · rw [show third f a p t = third f (a+4*f*b) (p+3*a*b+6*f*b^2)
        (t+2*p*b+3*a*b^2+4*f*b^3) by unfold third; ring]
    unfold third
    refine dvd_add (dvd_sub (dvd_mul_of_dvd_right h₃ _) ?_) ?_
    · rw [mul_assoc (4*f)]
      exact dvd_mul_of_dvd_right (by rw [show X^18 = (X:K[X])^6*X^12 by ring]
                                     exact mul_dvd_mul h₁ h₂) _
    rw [show X^18 = ((X:K[X])^6)^3 by ring]
    exact pow_dvd_pow_of_dvd h₁ _
  rw [show fourth f a p t s = fourth f (a+4*f*b) (p+3*a*b+6*f*b^2)
      (t+2*p*b+3*a*b^2+4*f*b^3) (s+t*b+p*b^2+a*b^3+f*b^4) by unfold fourth; ring]
  unfold fourth
  refine dvd_sub (dvd_add (dvd_sub (dvd_mul_of_dvd_right h₄ _) ?_) ?_) ?_
  · rw [mul_assoc (64*f^2)]
    apply dvd_mul_of_dvd_right
    rw [show X^24 = (X:K[X])^6*X^18 by ring]
    exact mul_dvd_mul h₁ h₃
  · rw [mul_assoc (16*f)]
    apply dvd_mul_of_dvd_right
    rw [show X^24 = ((X:K[X])^6)^2*X^12 by ring]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd h₁ _) h₂
  apply dvd_mul_of_dvd_right
  rw [show X^24 = ((X:K[X])^6)^4 by ring]
  exact pow_dvd_pow_of_dvd h₁ _

end J2.ThreeNinetyOne.Eleven
