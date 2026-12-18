module

public import J2.High384.Budget

/-! # The 23-fold position over the horizontal mass 88 -/

@[expose] public section
noncomputable section
namespace J2.High384
open Polynomial Poles Residue
open scoped Classical

open Minors TwentyThree
open ExtraTwentyThree (second_det)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B R G T H U V : Plane K} {A f g : K[X]} {z w J a b t : K}
    {D k i j m n q l d N : ℕ} {M : ℕ → K[X]}

/-- Prepared fractions extend a short moment table to all monomials
needed to read the variation at the marked point. -/
theorem values (h : Marked 32 P Q f J) (t : Minors.Table P Q B 64 100 1 M)
    (hb : border B = border P) :
    ∃ L, Values P Q L ∧ ∀ j ≤ 2, ∀ i ≤ 10, L i j = (M j).coeff i := by
  have hm : (border P).Monic := by rw [h.first]; exact h.monic.pow _
  have hd : (border P).natDegree = 64 := by rw [h.first,natDegree_pow,h.degree]
  have ht (j : ℕ) : ∃ D S, Piece P (y K^j*Q) D S 64 100 ∧ border D = border P :=
    prepared hm hd (by decide) (by decide) _
  choose D S hu hv using ht
  have hw : Values P Q (fun i j => entry (S j) i 63) :=
    fun i hi j => h.value (hu j) (hv j) hi
  refine ⟨_,hw,?_⟩
  intro j hj i hi
  obtain ⟨W,hW,he⟩ := t j hj
  rw [← he,slice_coeff]
  exact (hw i hi j).unique (h.value hW hb hi) (by omega)

theorem leading (h : Marked 32 P Q f J) (t : Minors.Table P Q B 64 100 1 M)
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


theorem track22 (g : Routed P Q H z 2 3 96 32 88 32 3 1 8 2 23 ⟨88,4,[]⟩) : False := by
  apply blocked g (.inl ⟨rfl,rfl⟩) (N := 100) (i := 17) (by decide)
  intro U V B J L hf ht hb _
  exact leading (TwentyThree.marked g.toBranch (.inr rfl) large_light hf) ht hb

theorem track23 (g : Routed P Q H z 2 3 96 32 88 32 3 1 8 2 23 ⟨88,4,[]⟩) : False :=
  track22 g

end J2.High384
