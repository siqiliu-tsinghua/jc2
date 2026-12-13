module

public import J2.TwoHundred.Angle
public import J2.TwoHundred.Cube

/-! # Incompatibility of the third-order approximation with the terminal bracket -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred
open Polynomial GD Residue

variable {K : Type*} [Field K] [CharZero K] {A B T : Polynomial K} {P Q U V S : Plane K}

theorem Angle.not_cube (h : Angle (unitLeading A) B) (ha : A.natDegree = 12)
    (ht : ∀ i, i ≠ 1 → i ≠ 4 → T.coeff i = 0)
    (he : ∀ i, 3 < i → A.coeff i = (T^3).coeff i) : False := by
  have hn : A ≠ 0 := by rintro rfl; rw [natDegree_zero] at ha; contradiction
  have hc := leadingCoeff_ne_zero.mpr hn
  have e₁ := he 6 (by decide)
  have e₂ := he 9 (by decide)
  have e₃ := he 12 (by decide)
  simp only [show T^3 = T*T*T by ring,coeff_product,Finset.sum_range_succ] at e₁ e₂ e₃
  norm_num at e₁ e₂ e₃
  simp (disch := decide) only [ht,mul_zero,zero_mul,add_zero,zero_add] at e₁ e₂ e₃
  apply h.scalars.cube
  rw [unitLeading,coeff_mul_C,coeff_mul_C]
  field_simp
  rw [← coeff_natDegree,ha,e₁,e₂,e₃]
  ring

variable [IsAlgClosed K]

theorem terminal_cube (h : Chart P Q 3 4 2 5 4) (t : Tie P Q 3 4 4 1 3)
    (hd : x K^3 ∣ P-S^3) : False := by
  have hs := starts_pow h.first hd.choose_spec (by decide) (by decide)
  have hb := hs.power_bound h.first (by decide) (by decide) t.first hd (by decide) (by decide)
  apply (angle h t).not_cube (T := initialCol S 1 3 4)
    (h.first.column_degree t.ap t.bp t.first)
  · intro i hi hi'
    by_cases he : i ≤ 4
    · exact hb.initial_gap t.coprime he (by omega)
    exact coeff_eq_zero_of_natDegree_lt ((hs.column_degree t.ap t.bp hb).trans_lt (by omega))
  · intro i hi
    have h₀ : (↑(3:ℕ):ℤ)*-((↑(1:ℕ):ℤ)*↑(4:ℕ)) = -((↑(1:ℕ):ℤ)*↑(3*4:ℕ)) := by decide
    have h₁ := hb.pow 3
    rw [h₀] at h₁
    have hh := t.first.initial_equal h₁ hd (i := i) (by omega)
    rw [initialCol,initialCol,← h₀,hb.reindex_pow,map_pow] at hh
    exact hh

end J2.TwoHundred
