module

public import J2.NinetyNine.EightResonance
public import J2.Double.CubicFactor

/-! # The exact cubic remainder after absorbing the last resonance -/

@[expose] public section
noncomputable section
namespace J2.NinetyNine.Eight
open MvPolynomial
open Double (errorPoly error_bound error_sub)

variable {K : Type*} [Field K] {P Q S T L : Plane K} {α : Family K} {c : K}

theorem error (h : P = S^2+C (2:K)*T) (α : Family K) (Q L : Plane K) :
    br α 2 3 P (errorPoly Q S T L) = C (2:K)*br α 2 3 P Q +
      C (6:K)*br α 1 4 S (T^2-S*L) - C (6:K)*br α 2 3 T L := by
  have h₁ := Double.error_identity 1 h Q L
  have h₀ := Double.error_identity 0 h Q L
  simp only [mul_one,mul_zero] at h₁ h₀
  rw [br_eq,br_eq,br_eq,br_eq,h₁,h₀]
  ring

theorem square (h : P = S^2+C (2:K)*T) (α : Family K) :
    br α 2 1 P S = C (2:K)*br α 2 1 T S := by
  have h₁ := Double.square_bracket 1 h
  have h₀ := Double.square_bracket 0 h
  simp only [mul_one,mul_zero] at h₁ h₀
  rw [br_eq,br_eq,h₁,h₀]
  ring

theorem pad_left (α : Family K) (c : K) (P V : Plane K) :
    br α 2 3 (P+C c*along (s α)^2) V = br α 2 3 P V := by
  have hd : pderiv 1 (along (s α)^2) = 0 := by rw [pderiv_pow,along_dy,mul_zero]
  have hr := log_pow α 2
  rw [Nat.cast_ofNat] at hr
  simp only [br,twist,map_add,pderiv_C_mul,hd,Int.cast_ofNat]
  linear_combination -C c*pderiv 1 V*hr

variable [CharZero K]

theorem absorb (h : P = S^2+C (2:K)*T)
    (hv : br α 2 3 P (errorPoly Q S T L) = C c*(along (s α)^2*br α 2 1 P S)) :
    let U := T+C (c/6)*along (s α)^2
    br α 2 3 P Q = C (3:K)*(br α 2 3 U L - br α 1 4 S (U^2-S*L)) := by
  let U := T+C (c/6)*along (s α)^2
  have he : br α 2 3 P (errorPoly Q S U L) = 0 := by
    unfold U
    rw [error_sub,show C (6:K)*(C (c/6)*along (s α)^2)*S = C c*(along (s α)^2*S) by
      rw [← mul_assoc,← map_mul,show (6:K)*(c/6) = c by ring,mul_assoc],
      br_sub,hv,show (3:ℤ) = 1+↑(2:ℕ) by decide,br_pad,sub_self]
  have hu : P+C (2*(c/6))*along (s α)^2 = S^2+C (2:K)*U := by
    rw [h,map_mul,show U = _ from rfl]
    ring
  have ht := error hu α Q L
  rw [pad_left,pad_left,he,map_ofNat,map_ofNat] at ht
  dsimp only
  rw [map_ofNat]
  apply mul_left_cancel₀ (show (2:Plane K) ≠ 0 by norm_num)
  linear_combination -ht

theorem reduce (hp : MonicY P 6) (hq : MonicY Q 9)
    (h : P = S^2+C (2:K)*T) (hs : MonicY S 3)
    (ht : Bound (axis 1) T 2) (hl : Bound (axis 1) L 1) (hr : Bound (axis 1) (T^2-S*L) 2)
    (hj : Bound (axis 1) (br α 2 3 P Q) 4) :
    ∃ c : K, let U := T+C c*along (s α)^2
      br α 2 3 P Q = C (3:K)*(br α 2 3 U L - br α 1 4 S (U^2-S*L)) := by
  have hps : Bound (axis 1) (br α 2 1 P S) 4 := by
    rw [square h]
    exact ((br_bound _ _ _ ht hs.bound).C_mul _).mono (by decide)
  have hb := error_bound (m := 3) (by decide) hq hs ht hl
  have hj' : Bound (axis 1) (br α 2 3 P (errorPoly Q S T L)) 4 := by
    rw [error h]
    exact ((hj.C_mul _).add ((br_bound _ _ _ hs.bound hr).C_mul _)).sub
      (((br_bound _ _ _ ht hl).C_mul _).mono (by decide))
  obtain ⟨c,he⟩ := trim hp hs hps hb (by decide) hj'
  exact ⟨c/6,absorb h he⟩

end J2.NinetyNine.Eight
