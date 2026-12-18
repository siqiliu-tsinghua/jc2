module

public import J2.RationalMinors.Regular

/-! # Translation of the first three Hankel determinants -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial
open scoped Classical

open Residue Minors RationalMinors
variable {K : Type*} [Field K] {P Q B : Plane K}
    {f g p : K[X]} {m N i j : ℕ} {M : ℕ → K[X]}

private theorem descend
    (u : Hankel.Read P ((y K+along p)^(i+1)*y K^j*Q) B m N f)
    (v : Hankel.Read P ((y K+along p)^i*y K^j*Q) B m N g) :
    Hankel.Read P ((y K+along p)^i*y K^(j+1)*Q) B m N (f + -p*g) := by
  convert u.add (mult v (-p)) using 2
  rw [map_neg]
  ring

theorem three (M : ℕ → K[X]) : (principal M 3).det =
    M 0*M 2*M 4-M 0*M 3*M 3-M 1*M 1*M 4+M 1*M 3*M 2+M 2*M 1*M 3-M 2*M 2*M 2 := by
  rw [Matrix.det_fin_three]
  norm_num [principal,block]

set_option maxHeartbeats 800000 in
theorem shift (t : Table P Q B m N 2 M) (hm : 0 < m) (p : K[X]) :
    ∃ L, Table (translateY p P) (translateY p Q) (translateY p B) m N 2 L ∧
      ∀ h, 1 ≤ h → h ≤ 3 → (principal L h).det = (principal M h).det := by
  have u (j : ℕ) (hj : j ≤ 4) :
      Hankel.Read (translateY p P) ((y K+along p)^j*y K^0*translateY p Q)
        (translateY p B) m N (M j) := by
    simpa only [pow_zero,mul_one,map_mul,translateY,subst_y,map_pow]
      using moved (t j hj) hm p
  have u00 := u 0 (by decide)
  have u10 := u 1 (by decide)
  have u20 := u 2 (by decide)
  have u30 := u 3 (by decide)
  have u40 := u 4 (by decide)
  have u01 := descend u10 u00
  have u11 := descend u20 u10
  have u21 := descend u30 u20
  have u31 := descend u40 u30
  have u02 := descend u11 u01
  have u12 := descend u21 u11
  have u22 := descend u31 u21
  have u03 := descend u12 u02
  have u13 := descend u22 u12
  have u04 := descend u13 u03
  let L (i : ℕ) :=
    if i = 0 then M 0 else
    if i = 1 then (M 1 + -p*M 0) else
    if i = 2 then ((M 2 + -p*M 1) + -p*(M 1 + -p*M 0)) else
    if i = 3 then (((M 3 + -p*M 2) + -p*(M 2 + -p*M 1)) + -p*((M 2 + -p*M 1) + -p*(M 1 + -p*M 0))) else
    ((((M 4 + -p*M 3) + -p*(M 3 + -p*M 2)) + -p*((M 3 + -p*M 2) + -p*(M 2 + -p*M 1))) + -p*(((M 3 + -p*M 2) + -p*(M 2 + -p*M 1)) + -p*((M 2 + -p*M 1) + -p*(M 1 + -p*M 0))))
  refine ⟨L,?_,?_⟩
  · intro j hj
    interval_cases j
    · rw [pow_zero,one_mul] at u00
      exact u00
    · rw [pow_zero,one_mul] at u01
      exact u01
    · rw [pow_zero,one_mul] at u02
      exact u02
    · rw [pow_zero,one_mul] at u03
      exact u03
    · rw [pow_zero,one_mul] at u04
      exact u04
  intro h hl hh
  interval_cases h
  · rw [one,one]; rfl
  · rw [two,two]
    norm_num [L]
    ring
  rw [three,three]
  norm_num [L]
  ring

end J2.Eight360
