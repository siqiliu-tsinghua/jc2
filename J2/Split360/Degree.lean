module

public import J2.Split360.Invariant

/-! # The degree bounds for the two invariant numerators -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q T : Plane K} {p q f g : K[X]} {m n : ℕ}
open RationalMinors

private theorem minus (h : Change 1 1 n f g) (h' : Change 1 1 n p q) :
    Change 1 1 n (f-p) (g-q) := by
  constructor
  · rw [map_sub]; exact h.bound.sub h'.bound
  rw [map_sub,map_sub,map_sub,h.plane,h'.plane]

private theorem plus (h : Change 1 1 n f g) (h' : Change 1 1 n p q) :
    Change 1 1 n (f+p) (g+q) := by
  simpa using minus h h'.neg

private theorem scalar (k : K) : Change 1 1 0 (C k) (C k) := by
  constructor
  · rw [along_C]; exact bound_C _ _
  rw [along_C,reindex_C]; simp

private theorem deg (h : Change 1 1 (↑(n+m:ℕ)) f g) (hd : X^m ∣ g) :
    f.natDegree ≤ n := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨i,he,hi⟩ := h.hit (by decide) (i := f.natDegree) (by
    rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hf)
  have : m ≤ i := le_of_not_gt fun hh => hi (X_pow_dvd_iff.mp hd _ hh)
  omega

private theorem raised (h : X^m ∣ f) (n : ℕ) : X^(m*n) ∣ f^n := by
  rw [pow_mul];exact pow_dvd_pow_of_dvd h n

theorem degrees (h : Bound (dir 1 1) P ↑(270:ℕ))
    (hy : Bound (axis 1) P ↑(45:ℕ)) (hp : Light.Deep 6 270 (translateY p (atInfinity 270 P))) :
    (sqRow P).natDegree ≤ 440 ∧ (fourthRow P).natDegree ≤ 880 := by
  have h₀ := RationalMinors.row h 45
  have h₁ := RationalMinors.row h 44
  have h₂ := RationalMinors.row h 43
  have h₃ := RationalMinors.row h 42
  have h₄ := RationalMinors.row h 41
  obtain ⟨hs,ht⟩ := shifted (reindex_y (w := dir 1 1) ↑(270:ℕ) hy) p
  have t₁ := hp.row (i := 6) (j := 44) (by decide)
  have t₂ := hp.row (i := 12) (j := 43) (by decide)
  have t₃ := hp.row (i := 18) (j := 42) (by decide)
  have t₄ := hp.row (i := 24) (j := 41) (by decide)
  constructor
  · apply deg (m := 12) (g := sqRow (atInfinity 270 P))
    · have hh := minus (n := 452) (((scalar 45).mul h₀).mul h₂)
        ((scalar 22).mul (h₁.pow 2))
      simpa only [map_ofNat,sqRow,quad,atInfinity,show 440+12 = 452 by decide] using hh
    rw [atInfinity,← hs,sqRow,quad]
    exact dvd_sub (dvd_mul_of_dvd_right t₂ _) (dvd_mul_of_dvd_right
      (show X^12 ∣ _ by exact raised t₁ 2) _)
  apply deg (m := 24) (g := fourthRow (atInfinity 270 P))
  · have ha := minus (n := 904) (((scalar 10125).mul (h₀.pow 3)).mul h₄)
      ((((scalar 9450).mul (h₀.pow 2)).mul h₁).mul h₃)
    have hb := minus ha (((scalar 4725).mul (h₀.pow 2)).mul (h₂.pow 2))
    have hc := plus hb ((((scalar 9135).mul h₀).mul (h₁.pow 2)).mul h₂)
    have hd := minus hc ((scalar 2233).mul (h₁.pow 4))
    simpa only [map_ofNat,fourthRow,fourth,atInfinity,show 880+24 = 904 by decide] using hd
  rw [atInfinity,← ht,fourthRow,fourth]
  have h₁₂ : X^12 ∣ _ := raised t₁ 2
  have h₂₄ : X^24 ∣ _ := raised t₂ 2
  have h₆₄ : X^24 ∣ _ := raised t₁ 4
  refine dvd_sub (dvd_add (dvd_sub (dvd_sub (dvd_mul_of_dvd_right t₄ _) ?_)
    (dvd_mul_of_dvd_right h₂₄ _)) ?_) (dvd_mul_of_dvd_right h₆₄ _)
  · rw [show 24 = 6+18 by decide,pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right t₁ _) t₃
  rw [show 24 = 12+12 by decide,pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_right h₁₂ _) t₂

variable [CharZero K] [IsAlgClosed K] {b e u v J : K}

theorem Board.degrees (h : Board P Q T b e u v J) :
    (sqRow (MvPolynomial.C u*P)).natDegree ≤ 440 ∧
      (fourthRow (MvPolynomial.C u*P)).natDegree ≤ 880 := by
  obtain ⟨p,hp⟩ := h.regular
  refine Split360.degrees ((total_bound h.horizontal.data.left).C_mul _)
    ((h.horizontal.minimal.horizontal h.horizontal.left).bound.C_mul _) (p := p) ?_
  rw [atInfinity,reindex_C_mul,translateY,map_mul,subst_C]
  exact hp.C_mul u

end J2.Split360
