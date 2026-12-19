module

public import J2.ThreeEightyNine.EightBox
import J2.ThreeEightyNine.Quartic.Weights
import J2.Octuple.Moments

/-! # Excluding the four octuple roots in degree 387 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]}

open scoped Classical

theorem four (h : Board P Q R f J) (h0 : f.rootMultiplicity 0 = 1)
    (hm : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (ht : (group f 8).card = 4) : False := by
  obtain ⟨U,V,D,T,_,_,g,hT,_,h₁,h₂,_⟩ := h.outside hm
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
  exact Quartic.moments g.toFace h0 hm ht (v:=v) (fun i hi => (hv i hi).1)
    (fun i hi => (hv i hi).2.2) (by simpa [b] using h₁) (by simpa [b] using hz)

end J2.ThreeEightyNine.Eights
