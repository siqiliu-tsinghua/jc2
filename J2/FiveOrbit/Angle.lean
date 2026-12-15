module

public import J2.FiveOrbit.Descent
public import J2.TwoForty.Triple.Cubic

/-! # The first weighted root forces the missing odd coefficients of the triple angle -/

@[expose] public section
noncomputable section
namespace J2.FiveOrbit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}
variable {k r s : ℕ}

open TwoForty.First
variable {A B R : K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem shape (hd : R.natDegree ≤ 5) (hr : ∀ j ≤ 5, ¬ 2 ∣ 5-j → R.coeff j = 0) :
    R = C (R.coeff 5)*X^5+C (R.coeff 3)*X^3+C (R.coeff 1)*X := by
  ext i
  rw [← pow_one (X : K[X])] -- keep the last monomial in coefficient form
  simp only [one_mul,← pow_mul,coeff_add,coeff_C_mul_X_pow]
  by_cases hi : 5 < i
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]
    simp [show i ≠ 5 by omega,show i ≠ 3 by omega,show i ≠ 1 by omega]
  interval_cases i <;> norm_num [hr 0 (by decide) (by decide),hr 2 (by decide) (by decide),
    hr 4 (by decide) (by decide)]

omit [CharZero K] [IsAlgClosed K] in
theorem cube_rows (a b c : K) :
    let R := (C a*X^5+C b*X^3+C c*X)^3
    R.coeff 15 = a^3 ∧ R.coeff 13 = 3*a^2*b ∧ R.coeff 11 = 3*a^2*c+3*a*b^2 ∧
      R.coeff 9 = b^3+6*a*b*c := by
  have he : (C a*X^5+C b*X^3+C c*X)^3 =
      C (a^3)*X^15+C (3*a^2*b)*X^13+C (3*a^2*c+3*a*b^2)*X^11+
      C (b^3+6*a*b*c)*X^9+C (3*a*c^2+3*b^2*c)*X^7+C (3*b*c^2)*X^5+C (c^3)*X^3 := by
    simp only [map_pow,map_mul,map_add,map_ofNat]; ring
  simp only [he,coeff_add,coeff_C_mul_X_pow]
  norm_num

omit [IsAlgClosed K] in
theorem gaps (w : EndForm 3 4 3 2 A B u v) (hv : v ≠ 0)
    (hd : R.natDegree ≤ 5) (hr : ∀ j ≤ 5, ¬ 2 ∣ 5-j → R.coeff j = 0)
    (he : ∀ j, 15 < 8+j → (X^6*A).coeff j = (R^3).coeff j) :
    ∀ j ≤ 9, ¬ 4 ∣ 9-j → A.coeff j = 0 := by
  obtain ⟨f,g,m⟩ := w.compress hv (by decide) (by decide) (by decide) (q := 10) rfl
  obtain ⟨x,y,z,d,hp,hs⟩ := TwoForty.First.data m
  have read (i : ℕ) (hi : i ≤ 3) :
      u^3*f.coeff i = (R^3).coeff (9-i*2+6) := by
    have hh := he (9-i*2+6) (by omega)
    rw [coeff_X_pow_mul] at hh
    exact (reflect_row m.small (i := i) (by omega)).symm.trans hh
  let s := R.coeff 5
  let t := R.coeff 3
  let l := R.coeff 1
  obtain ⟨h₀,h₁,h₂,h₃⟩ := cube_rows s t l
  have hR : (C s*X^5+C t*X^3+C l*X)^3 = R^3 := congrArg (· ^ 3) (shape hd hr).symm
  rw [hR] at h₀ h₁ h₂ h₃
  have h₀' : u^3 = s^3 := by
    rw [← h₀]
    exact (show A.coeff 9 = u^3 from w.leadA).symm.trans (by
      have hh := he (9+6) (by decide)
      rw [coeff_X_pow_mul] at hh
      exact hh)
  have sn : s ≠ 0 := by intro hz; exact pow_ne_zero 3 m.unit (h₀'.trans (by simp [hz]))
  have e₁ : u^3*f.coeff 1 = 3*s^2*t := (read 1 (by decide)).trans h₁
  have e₂ : u^3*f.coeff 2 = 3*s^2*l+3*s*t^2 := (read 2 (by decide)).trans h₂
  have e₃ : u^3*f.coeff 3 = t^3+6*s*t*l := (read 3 (by decide)).trans h₃
  rw [hp.one,h₀'] at e₁
  have ht : t = s*x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 sn)
    linear_combination -e₁/3
  rw [hp.two,h₀',ht] at e₂
  have hl : l = s*y := by
    apply mul_left_cancel₀ (pow_ne_zero 2 sn)
    linear_combination -e₂/3
  rw [hp.three,h₀',ht,hl] at e₃
  have hz : z = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 sn)
    linear_combination e₃
  have hx := hs.forced hz
  intro i hi hgap
  by_cases hh : ¬2 ∣ 9-i
  · exact w.first i hi hh
  have : i = 7 ∨ i = 3 := by omega
  rcases this with rfl|rfl
  · exact (reflect_row m.small (i := 1) (by decide)).trans (by simp [hp.one,hx])
  exact (reflect_row m.small (i := 3) (by decide)).trans (by simp [hp.three,hx,hz])

end J2.FiveOrbit
