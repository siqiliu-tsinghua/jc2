module

public import J2.GD.Flux.Next

/-! # Removing common powers from a two-factor differential operator -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] {S M U W H : Polynomial K} {a b c e i n : ℕ} {j : K}

def twoFactor (a b c : ℕ) (S M W : Polynomial K) :=
  (a:Polynomial K)*S*M*derivative W-b*derivative S*M*W-c*S*derivative M*W

theorem twoFactor_swap (a b c : ℕ) (S M W : Polynomial K) :
    twoFactor a b c S M W = twoFactor a c b M S W := by
  unfold twoFactor
  ring

theorem twoFactor_scale (a b c : ℕ) (S M W : Polynomial K) (j : K) :
    twoFactor a b c S M (C j*W) = C j*twoFactor a b c S M W := by
  rw [twoFactor,twoFactor,derivative_C_mul]; ring

variable [CharZero K]

theorem factor_left (hs : S ≠ 0) (hc : IsCoprime S (derivative S*M)) (hb : 0 < b)
    (h : twoFactor a (b+a*i) c S M W = S^i*H) :
    ∃ U, twoFactor a b c S M U = H := by
  induction i generalizing W with
  | zero => exact ⟨W,by simpa using h⟩
  | succ i ih =>
    have hd : S ∣ W := by
      apply hc.dvd_of_dvd_mul_left
      have hu : IsUnit ((↑(b+a*(i+1):ℕ)):Polynomial K) := by
        rw [← C_eq_natCast,isUnit_C,isUnit_iff_ne_zero,Nat.cast_ne_zero]
        omega
      apply hu.dvd_mul_left.mp
      refine ⟨a*M*derivative W-c*derivative M*W-S^i*H,?_⟩
      rw [twoFactor,pow_succ] at h
      linear_combination -h
    obtain ⟨V,rfl⟩ := hd
    apply ih (W := V)
    apply mul_left_cancel₀ hs
    rw [twoFactor,pow_succ,derivative_mul] at h
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at h
    rw [twoFactor,Nat.cast_add,Nat.cast_mul]
    linear_combination h

/-- Remove an arbitrary common denominator from a primitive.
Both logarithmic weights remain strictly positive at every step. -/
theorem descend (hs : S ≠ 0) (hm : M ≠ 0)
    (h₁ : IsCoprime S (derivative S*M)) (h₂ : IsCoprime M (derivative M*S))
    (hb : 0 < b) (hc : 0 < c) (hj : j ≠ 0)
    (h : twoFactor a (b+a*(e*n)) (c+a*n) S M W = (S^e*M)^n*(C j*H)) :
    ∃ U, twoFactor a b c S M U = H := by
  rw [mul_pow,← pow_mul,mul_assoc] at h
  obtain ⟨V,hV⟩ := factor_left hs h₁ hb h
  rw [twoFactor_swap] at hV
  obtain ⟨U,hU⟩ := factor_left hm h₂ hc hV
  refine ⟨C j⁻¹*U,?_⟩
  rw [twoFactor_scale,twoFactor_swap,hU,← mul_assoc,← map_mul,inv_mul_cancel₀ hj,map_one,one_mul]

end J2.GD
