module

public import J2.TripleClock.Base
public import J2.Eightfold.MotherAffine
public import J2.GD.Orders

/-! # From the degree-27 base to the normalized clock and its auxiliary polynomial -/

@[expose] public section
noncomputable section
namespace J2.TripleClock
open Polynomial Eightfold Eightfold.Mother

variable {K : Type*} [Field K] {F L R V H S T : K[X]} {a b c d e z w u k l j : K}
    {i n m : ℕ}

variable [CharZero K] [IsAlgClosed K]

/-- Remove the six distinct roots of the degree-eighteen clock. -/
theorem residual (h : Clock 2 3 (F^8*L) S 1) (hf : F.Monic) (df : F.natDegree = 3)
    (hl : L.Monic) (dl : L.natDegree = 3)
    (ho : ∀ x : K, (F^8*L).rootMultiplicity x ≤ 8) (hs : ∀ x : K, L.rootMultiplicity x ≤ 1) :
    ∃ R, R.natDegree = 12 ∧ clockOp F L R = 1 := by
  have hm := hf.mul hl
  have hdiv : F*L ∣ S := by
    apply GD.dvd_of_orders hm.ne_zero
    intro x
    have hz := ho x
    have h₀ := hs x
    rw [rootMultiplicity_mul h.nz,order_pow hf.ne_zero] at hz
    rw [rootMultiplicity_mul hm.ne_zero]
    by_cases hp : 0 < F.rootMultiplicity x+L.rootMultiplicity x
    · have hr : (F^8*L).IsRoot x := by
        rw [← rootMultiplicity_pos h.nz,rootMultiplicity_mul h.nz,order_pow hf.ne_zero]
        omega
      have := (rootMultiplicity_pos h.nonzero).mpr (h.at_root hr).1
      omega
    omega
  obtain ⟨R,hr⟩ := hdiv
  have hn := h.nonzero
  rw [hr] at hn
  have dg : S.natDegree = 3+3+R.natDegree := by
    rw [hr,natDegree_mul hm.ne_zero (right_ne_zero_of_mul hn),hf.natDegree_mul hl,df,dl]
  have hh : (F^8*L).natDegree = 27 := by
    rw [(hf.pow 8).natDegree_mul hl,natDegree_pow,df,dl]
  have dd := h.degree (by omega) (by omega)
  refine ⟨R,by omega,?_⟩
  have he := h.eqn
  rw [hr,derivative_mul,derivative_pow,derivative_mul,derivative_mul] at he
  norm_num [map_ofNat] at he
  apply mul_left_cancel₀ h.nz
  rw [clockOp]
  linear_combination he

omit [IsAlgClosed K] in
theorem model (he : clockOp ((X-C z)*(X-C w)*(X-C u)) L R = 1)
    (hl : L.Monic) (dl : L.natDegree = 3) (dr : R.natDegree = 12)
    (hm : Match (z-u) (w-u) k l (L.comp (X+C u))) :
    ∃ L R V, Model (z-u) (w-u) k l L R V := by
  have ht := transport he (Y := X+C u) (d := 1) (by simp)
  have hf : ((X-C z)*(X-C w)*(X-C u)).comp (X+C u) = cubic (z-u) (w-u) := by
    simp only [mul_comp,sub_comp,C_comp,X_comp,cubic,map_sub]
    ring
  rw [hf,map_one] at ht
  have hd : (R.comp (X+C u)).natDegree = 12 := by
    rw [natDegree_comp,natDegree_X_add_C,mul_one,dr]
  have hn : R.comp (X+C u) ≠ 0 := fun h => by rw [h,natDegree_zero] at hd; omega
  let d := (R.comp (X+C u)).leadingCoeff⁻¹
  let A := R.comp (X+C u)*C d
  have h₁ := inv_ne_zero (leadingCoeff_ne_zero.mpr hn)
  have h₂ : A.Monic := monic_mul_leadingCoeff_inv hn
  have h₃ : A.natDegree = 12 := by rw [show A = _ from rfl,natDegree_mul_C h₁,hd]
  have h₄ : clockOp (cubic (z-u) (w-u)) (L.comp (X+C u)) A = C d := by
    unfold A clockOp
    rw [derivative_mul,derivative_C]
    unfold clockOp at ht
    linear_combination C d*ht
  have h₅ := hl.comp (monic_X_add_C u) (by simp)
  have h₆ : (L.comp (X+C u)).natDegree = 3 := by rw [natDegree_comp,natDegree_X_add_C,mul_one,dl]
  obtain ⟨V,hv,vd,h₇⟩ := auxiliary (cubic_monic ..) (cubic_degree ..) h₅ h₆ h₂ h₃ h₁ h₄
  exact ⟨_,_,_,hm,h₅,h₆,h₂,h₃,hv,vd,⟨d,h₄⟩,h₇⟩

end J2.TripleClock
