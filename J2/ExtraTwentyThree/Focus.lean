module

public import J2.TwentyThree.End
public import J2.RationalMinors.Budget
public import J2.Residue.Prepare

/-! # The leading coefficient of the second principal minor at a marked point -/

@[expose] public section
noncomputable section
namespace J2.ExtraTwentyThree
open Polynomial Residue Poles Minors TwentyThree

variable {K : Type*} [Field K] {P Q B R G T : Plane K}
    {A f g : K[X]} {z w J a b : K} {i j m n : ℕ} {M : ℕ → K[X]}
open scoped Classical
variable [CharZero K] [IsAlgClosed K]

/-- Prepared fractions extend a short moment table to all monomials
needed to read the variation at the marked point. -/
theorem values (h : Marked 28 P Q f J) (t : Minors.Table P Q B 56 100 1 M)
    (hb : border B = border P) :
    ∃ L, Values P Q L ∧ ∀ j ≤ 2, ∀ i ≤ 10, L i j = (M j).coeff i := by
  have hm : (border P).Monic := by rw [h.first]; exact h.monic.pow _
  have hd : (border P).natDegree = 56 := by rw [h.first,natDegree_pow,h.degree]
  have ht (j : ℕ) : ∃ D S, Piece P (y K^j*Q) D S 56 100 ∧ border D = border P :=
    prepared hm hd (by decide) (by decide) _
  choose D S hu hv using ht
  have hw : Values P Q (fun i j => entry (S j) i 55) :=
    fun i hi j => h.value (hu j) (hv j) hi
  refine ⟨_,hw,?_⟩
  intro j hj i hi
  obtain ⟨W,hW,he⟩ := t j hj
  rw [← he,slice_coeff]
  exact (hw i hi j).unique (h.value hW hb hi) (by omega)

omit [CharZero K] [IsAlgClosed K] in
theorem second_det (M : ℕ → K[X]) : (principal M 2).det = M 0*M 2-M 1*M 1 := by
  rw [principal,block,Matrix.det_fin_two]
  rfl

theorem leading (h : Marked 28 P Q f J) (t : Minors.Table P Q B 56 100 1 M)
    (hb : border B = border P) :
    X^17 ∣ (principal M 2).det ∧ (principal M 2).det.coeff 17 ≠ 0 := by
  obtain ⟨L,hL,he⟩ := values h t hb
  obtain ⟨_,_,_,s⟩ := h.site
  have hn : (M 0).coeff 8 ≠ 0 := by rw [← he 0 (by decide) 8 (by decide)]; exact (hL.nonzero s).1
  have hn' : (M 2).coeff 9 ≠ 0 := by
    rw [← he 2 (by decide) 9 (by decide)]
    intro hz
    apply h.tilt
    rw [hL.quiet s hz,coeff_zero]
  have hv (j : ℕ) (hj : j ≤ 2) : X^(if j = 0 then 8 else 9) ∣ M j := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [← he _ hj _ (by split at hi <;> omega)]
    exact hL.early s (by split at hi <;> omega) (by omega) (by split at hi <;> omega)
  obtain ⟨U,hu⟩ := (show X^8 ∣ M 0 from hv 0 (by decide))
  obtain ⟨V,hv'⟩ := (show X^9 ∣ M 1 from hv 1 (by decide))
  obtain ⟨W,hw⟩ := (show X^9 ∣ M 2 from hv 2 (by decide))
  rw [hu,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero] at hn
  rw [hw,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero] at hn'
  rw [second_det,hu,hv',hw,show X^8*U*(X^9*W)-X^9*V*(X^9*V) =
    X^17*(U*W-X*V^2) by ring]
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero]
  simp [hn,hn']

theorem visible (h : Marked 28 (center z P) (center z Q) f J)
    (t : Minors.Table P Q B 56 100 1 M) (hb : border B = border P) :
    X^17 ∣ (principal M 2).det ∧ (principal M 2).det.coeff 17 ≠ 0 := by
  have hh := leading h (t.centered (by decide) z) (by rw [border_center,border_center,hb])
  rw [show (principal M 2).det = (principal (fun j => Minors.mixed z M j 0) 2).det by
    rw [second_det,second_det]
    simp only [Minors.mixed]
    ring]
  exact hh

end J2.ExtraTwentyThree
