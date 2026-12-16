module

public import J2.GD.Jet.CubicTop

/-! # Normalizing the short cubic remainders at their leading terms -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial GD

variable {K : Type*} [Field K] {S M U Z s m u z : K[X]}

structure Short (s m u z : K[X]) : Prop where
  base : s.eval 0 ≠ 0
  dn : u.natDegree ≤ 4
  dz : z.natDegree ≤ 2
  monic : u.coeff 4 = 1
  top : z.coeff 2 = 1
  first : 4*s*u = 3*m^2+X^10*z
  second : 9*m*z = 8*u^2+X^8

variable [CharZero K]

theorem shorten (h : CubicTop S M U Z 8 6 4 2 10) (hn : S.coeff 8 ≠ 0) :
    ∃ s m u z : K[X], Short s m u z := by
  let a := S.coeff 8
  let s := C a⁻¹*S
  let m := C (-(a^2)⁻¹)*M
  let u := C (3/(4*a^3))*U
  let z := C (-3/(a^4))*Z
  have ha : a ≠ 0 := hn
  have hc := C_ne_zero.mpr ha
  have he : C a*s = S := by
    unfold s
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
  have hm : C a^2*m = -M := by
    unfold m
    rw [← mul_assoc,← map_pow,← map_mul,mul_neg,mul_inv_cancel₀ (pow_ne_zero _ ha)]
    simp
  have hu : 4*C a^3*u = 3*U := by
    unfold u
    rw [← mul_assoc,← map_pow,← map_ofNat C 4,← map_mul,← map_mul,
      mul_div_cancel₀ _ (by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha)),map_ofNat]
  have hz : C a^4*z = -3*Z := by
    unfold z
    rw [← mul_assoc,← map_pow,← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ ha),map_neg,map_ofNat]
  refine ⟨s,m,u,z,by simp [s,h.base,ha],natDegree_C_mul_le .. |>.trans h.tail,
    natDegree_C_mul_le .. |>.trans h.error,?_,?_,?_,?_⟩
  · unfold u
    rw [coeff_C_mul,div_mul_eq_mul_div,h.utop]
    exact div_self (by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
  · unfold z
    rw [coeff_C_mul,h.ztop]
    change -3/a^4 * (-a^4/3) = 1
    field_simp
  · apply mul_left_cancel₀ (pow_ne_zero 4 hc)
    rw [show C a^4*(4*s*u) = C a*s*(4*C a^3*u) by ring,he,hu,
      show C a^4*(3*m^2+X^10*z) = 3*(C a^2*m)^2+X^10*(C a^4*z) by ring,hm,hz]
    linear_combination -3*h.relation
  · have hl : 9*(U^2-6*M*Z) = -2*X^8*C a^6 := by
      rw [h.last,show (2*4:ℕ) = 8 by decide,show S.coeff 8 = a from rfl]
      have he' : 9*C (-(2/9)*a^6) = -2*C a^6 := by
        rw [← map_ofNat C 9,← map_mul,show (9:K)*(-(2/9)*a^6) = -2*a^6 by ring,
          map_mul,map_neg,map_ofNat,map_pow]
      linear_combination X^8*he'
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K[X]) ≠ 0) (pow_ne_zero 6 hc))
    rw [show 2*C a^6*(9*m*z) = 18*(C a^2*m)*(C a^4*z) by ring,hm,hz,
      show 2*C a^6*(8*u^2+X^8) = (4*C a^3*u)^2+2*X^8*C a^6 by ring,hu]
    linear_combination -hl

theorem Short.unit (h : Short s m u z) : u.eval 0 ≠ 0 := by
  have hn : u ≠ 0 := by intro he; simpa [he] using h.monic
  have hz : z ≠ 0 := by intro he; simpa [he] using h.top
  have left (i j : ℕ) (hd : X^i ∣ m) (hi : j ≤ 2*i) (hj : j ≤ 10) : X^j ∣ u := by
    apply (xpow_cancel (f := 4*s) (by norm_num [h.base])).mp
    rw [h.first]
    exact dvd_add (dvd_mul_of_dvd_right (xpow_pow hd (by omega)) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _)
  have right (i j : ℕ) (hd : X^i ∣ u) (hi : j+2 ≤ 2*i) (hj : j+2 ≤ 8) : X^j ∣ m := by
    by_cases he : m = 0
    · rw [he]; exact dvd_zero _
    have hb : X^(j+2) ∣ m*z := by
      apply (xpow_cancel (f := 9) (by norm_num)).mp
      rw [← mul_assoc,h.second]
      exact dvd_add (dvd_mul_of_dvd_right (xpow_pow hd (by omega)) _) (pow_dvd_pow _ hj)
    have hw := xt_mul he hz hb
    have := (natTrailingDegree_le_natDegree z).trans h.dz
    exact dvd_of_xt (by omega)
  intro he
  have hx := congrArg (eval 0) h.first
  norm_num [he] at hx
  have h₀ : X^1 ∣ m := by rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero]; exact hx
  have h₂ := left 1 2 h₀ (by decide) (by decide)
  have h₃ := right 2 2 h₂ (by decide) (by decide)
  have h₄ := left 2 4 h₃ (by decide) (by decide)
  have h₅ := right 4 6 h₄ (by decide) (by decide)
  have h₆ := left 6 5 h₅ (by decide) (by decide)
  exact one_ne_zero (h.monic.symm.trans (X_pow_dvd_iff.mp h₆ 4 (by decide)))

end J2.TwentyThree
