module

public import J2.GD.Jet.Theta

/-! # A second congruence for a near-square input to the three-halves jet -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {f g S M U Z : Polynomial K} {q d : ℕ}

/-- Write the first two terms of the binomial expansion as polynomials.
The first error starts at twice the order of the perturbation. -/
theorem Jet.cubic_tail (h : Jet 3 2 (3*q+d) f g) (hs : S.eval 0 = 1) (hq : 0 < q)
    (hm : f = S^2+X^q*M) :
    ∃ U, 8*g = 8*S^3+12*S*X^q*M+3*(X^q)^2*U := by
  have hz : (X^q : K[X]).eval 0 = 0 := by simp [hq.ne']
  have hd : X^(q*2) ∣ 8*g-(8*S^3+12*S*X^q*M) := by
    apply (xpow_cancel (f := 2*g+2*S^3+3*S*X^q*M)
      (by norm_num [h.value,hs,hz,hq.ne'])).mp
    obtain ⟨R,hr⟩ := (pow_dvd_pow X (by omega : q*2 ≤ 3*q+d)).trans h.agree
    rw [hm,pow_mul] at hr
    refine ⟨16*R+12*S^2*M^2+16*X^q*M^3,?_⟩
    rw [pow_mul]
    linear_combination 16*hr
  obtain ⟨V,hv⟩ := hd
  rw [pow_mul] at hv
  let a : K[X] := C (1/3:K)
  have ha : 3*a = 1 := by
    unfold a
    rw [← Nat.cast_ofNat,← C_eq_natCast,← map_mul]
    norm_num
  refine ⟨a*V,?_⟩
  linear_combination hv-(X^q)^2*V*ha

/-- The next error is controlled by a second, shorter, polynomial congruence.
Only two divisions by powers of X are needed. -/
theorem Jet.cubic_gap (h : Jet 3 2 (3*q+d) f g) (hs : S.eval 0 = 1) (hd : d ≤ q)
    (hm : f = S^2+X^q*M) (hu : 8*g = 8*S^3+12*S*X^q*M+3*(X^q)^2*U) :
    ∃ Z, M^2-S*U = X^q*Z ∧ X^d ∣ U^2-6*M*Z := by
  obtain ⟨R,hr⟩ := h.agree
  rw [hm,Nat.mul_comm 3 q,pow_add,pow_mul] at hr
  have hw : 48*S^2*(M^2-S*U) = X^q*(72*S*M*U-64*M^3+9*X^q*U^2-64*X^d*R) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero q X_ne_zero))
    linear_combination (8*g+(8*S^3+12*S*X^q*M+3*(X^q)^2*U))*hu-64*hr
  obtain ⟨Z,hZ⟩ := (xpow_cancel (q := q) (f := 48*S^2) (g := M^2-S*U)
    (by norm_num [hs])).mp ⟨_,hw⟩
  refine ⟨Z,hZ,(xpow_cancel (f := 8*S^2) (by norm_num [hs])).mp ?_⟩
  have hc : 48*S^2*Z = 72*S*M*U-64*M^3+9*X^q*U^2-64*X^d*R := by
    rw [hZ] at hw
    exact mul_left_cancel₀ (pow_ne_zero q X_ne_zero) (by linear_combination hw)
  obtain ⟨W,hW⟩ := pow_dvd_pow (X:K[X]) hd
  refine ⟨W*(-8*Z*(S*U+M^2)+72*M^2*Z-9*M*U^2)+64*M*R,?_⟩
  rw [hW] at hZ hc
  linear_combination -M*hc+(-8*(S*U+M^2)+72*M^2)*hZ

end J2.GD
