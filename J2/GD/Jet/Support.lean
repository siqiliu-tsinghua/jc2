module

public import J2.GD.Jet.Theta

/-! # Spacing of a fractional power and its first nonzero source -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {m n q b : ℕ} {f g : Polynomial K}

/-- The truncated root inherits the spacing of its input. -/
theorem Jet.spacing (h : Jet m n q f g) (hf : ∀ i, ¬ b ∣ i → f.coeff i = 0)
    (i : ℕ) (hi : i < q) (hb : ¬ b ∣ i) : g.coeff i = 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hn : i ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
    apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr h.den.ne')
      (Nat.cast_ne_zero.mpr hn) : (n:K)*i ≠ 0)
    rw [h.recurrence i hi,mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    by_cases ht : b ∣ j+1
    · rw [ih _ (by omega) (by omega) (fun he =>
        hb (by simpa only [Nat.add_sub_of_le hj'] using dvd_add ht he)),mul_zero]
    rw [hf _ ht,mul_zero,zero_mul]

/-- If the truncated root is already shorter than the source index, a
nonzero monomial source must occur at an index with the same spacing. -/
theorem source_spacing {a : K} (ha : a ≠ 0) (hn : 0 < n)
    (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) (hd : g.natDegree < q)
    (he : theta m n f g = C a*X^q) (hs : ∀ i, ¬ b ∣ i → f.coeff i = 0) :
    b ∣ q := by
  rw [coeff_zero_eq_eval_zero] at hf hg
  have h := (jet_iff hn hf hg (q := q) (m := m)).mpr
    (by rw [he]; exact dvd_mul_left _ _)
  by_contra hv
  have hx := theta_recurrence m n g hf q
  rw [he,coeff_C_mul,coeff_X_pow_self,mul_one,coeff_eq_zero_of_natDegree_lt hd,mul_zero,sub_zero] at hx
  apply ha
  rw [hx]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  by_cases ht : b ∣ j+1
  · rw [h.spacing hs _ (by omega) (fun hw =>
      hv (by simpa only [Nat.add_sub_of_le hj'] using dvd_add ht hw)),mul_zero]
  rw [hs _ ht,mul_zero,zero_mul]

theorem quadratic_source {a : K} (ha : a ≠ 0) (hn : 0 < n)
    (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) (hd : g.natDegree < q)
    (he : theta m n f g = C a*X^q) (hs : f.natDegree ≤ 2) (hq : ¬ 2 ∣ q) :
    f.coeff 1 ≠ 0 := by
  intro hz
  refine hq (source_spacing ha hn hf hg hd he ?_)
  intro i hi
  by_cases h : 2 < i
  · exact coeff_eq_zero_of_natDegree_lt (hs.trans_lt h)
  rwa [show i = 1 by omega]

end J2.GD
