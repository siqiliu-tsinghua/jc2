module

public import J2.TwoHundred.Seven.Second

/-! # The last angular equation as a truncated 5/3 power -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Seven
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {f g p q t u : Polynomial K} {d c b κ r l : K}

theorem Model.obstruction (h : Model f g p q t u d c b κ) (hs : First f g p q r l) :
    ∃ N : Polynomial K, N.natDegree ≤ 11 ∧
      GD.theta 5 3 f N = X^11*(5*X*corrected r f t-54*f) := by
  obtain ⟨U,ht,hu,he⟩ := h.correction hs
  let D := det f g (corrected r f t) U
  have hd : D.natDegree ≤ 15 := det_bound h.df.le h.dg.le ht hu
  let V := C κ⁻¹*D
  have hv : GD.shifted 5 3 4 f V = X^15*(5*X*corrected r f t-54*f) := by
    have hl := parameter h.corner (corrected r f t) U (show 5+2 = 7 from rfl)
    rw [he] at hl
    have hi : C κ⁻¹*C κ = (1 : Polynomial K) := by rw [← map_mul,inv_mul_cancel₀ h.kn,map_one]
    rw [show V = C κ⁻¹*D from rfl,GD.shifted_scale]
    change GD.shifted 5 3 4 f D = _ at hl
    rw [hl]
    push_cast
    linear_combination X^15*(5*X*corrected r f t-54*f)*hi
  obtain ⟨N,hn⟩ := GD.shifted_start (h := 4) (q := 15) (m := 5) (by decide : 0 < 3)
    h.f0 (show X^15 ∣ GD.shifted 5 3 4 f V by rw [hv]; exact dvd_mul_right _ _) (by decide)
  refine ⟨N,?_,?_⟩
  · by_cases hz : N = 0
    · simp [hz]
    have hh : V.natDegree ≤ 15 := (natDegree_C_mul_le ..).trans hd
    rw [hn,natDegree_mul (pow_ne_zero _ X_ne_zero) hz,natDegree_X_pow] at hh
    omega
  · rw [hn,GD.shifted_factor] at hv
    apply mul_left_cancel₀ (pow_ne_zero 4 (show (X:Polynomial K) ≠ 0 from X_ne_zero))
    rw [hv]
    ring

end J2.TwoHundred.Seven
