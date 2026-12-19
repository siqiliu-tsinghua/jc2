module

public import J2.ThreeEightyNine.EightBox
public import J2.Octuple.Moments

/-! # Reading the first two moments after the exterior normalization -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ}

open scoped Classical

theorem Board.values (g : Board P Q R f J) (h0 : f.rootMultiplicity 0 = 1)
    (hm : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (hT : Rows P Q T) (h₁ : ¬ Lead T 1) (h₂ : ¬ Lead T 2) :
    ∃ v : K → K, (∀ i ∈ group f 8, v i ≠ 0 ∧ Octuple.Signal P Q i (v i) ∧
      Eightfold.Angle.Law (3*J) (amplitude f 8 i) (v i)) ∧
      ∑ i ∈ group f 8, v i = 0 ∧ ∑ i ∈ group f 8, i*v i = 0 := by
  obtain ⟨v,hv⟩ := Octuple.signals g.toFace
  have hs := Octuple.leading_sum g.toFace h0 hm (v:=v) (fun i hi => (hv i hi).2.1) hT
  let b := fun j : ℕ => ∑ i ∈ group f 8, i^j*v i
  have he (q : ℕ) := At.det (r := fun _ : Fin q => 3) (s := fun _ => 0)
    (A := principal (forward T 66) q) (G := Matrix.of fun r s : Fin q => b (r.val+s.val))
    fun r s => hs (r.val+s.val)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_zero,add_zero]
    at he
  rw [Lead,not_not,(he 1).coeff,Matrix.det_fin_one] at h₁
  rw [Lead,not_not,(he 2).coeff,Matrix.det_fin_two] at h₂
  norm_num at h₁ h₂
  have hz : b 1 = 0 := by simpa [h₁] using h₂
  exact ⟨v,hv,by simpa [b] using h₁,by simpa [b] using hz⟩

end J2.ThreeEightyNine.Eights
