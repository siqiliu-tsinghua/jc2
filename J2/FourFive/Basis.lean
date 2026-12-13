module

public import J2.FourFive.Turn

/-! # Reading even and odd rows in the basis of a monic quadratic -/

@[expose] public section
noncomputable section
namespace J2.FourFive
open Light MvPolynomial Residue

variable {K : Type*} [Field K] {f g u : Polynomial K} {T S : Plane K} {i : ℕ}

def rowTerm (n : ℕ) (f g : Polynomial K) : Plane K :=
  x K^n*(along f+along g*y K)

theorem separate (hu : MonicY S 2) (he : rowTerm i f g + T*S = 0) :
    f = 0 ∧ g = 0 ∧ T = 0 := by
  have hl : Low (rowTerm i f g) 2 := low_pad (((along_bound f).mono (by decide)).add
    (((along_bound g).mul (bound_y K _)).mono (by decide))) _
  have hz : rowTerm i f g = 0 := by
    ext d
    have hd := low_cancel (V := 1) (H := T) (n := d 0+1) hl hu
      (by rw [map_one]; exact ⟨0,1,by simp⟩) (by rw [mul_one,he]; exact dvd_zero _)
    rw [AddMonoidAlgebra.coeff_zero,← idx_eta d]
    exact x_dvd_entry hd (Nat.lt_succ_self _) _
  rw [hz,zero_add,mul_eq_zero] at he
  have ht := he.resolve_right (fun h => hu.border_ne (by rw [h,map_zero]))
  have hh := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (X_ne_zero _))
  rw [show y K = y K^1 by rw [pow_one]] at hh
  have h₀ := congrArg (fun a => slice a 0) hh
  have h₁ := congrArg (fun a => slice a 1) hh
  simp only [slice_add,slice_along,slice_along_term,slice_zero] at h₀ h₁
  exact ⟨by simpa using h₀,by simpa using h₁,ht⟩

end J2.FourFive
