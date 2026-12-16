module

public import J2.Quartic.End

/-! # Reading the five equations off the parabolic Jacobian -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K]

theorem coeffX_dx (P : Plane K) (i : ℕ) :
    coeffX (pderiv 0 P) i = (i+1:Polynomial K)*coeffX P (i+1) := by
  ext j
  rw [coeffX_coeff,entry_dx,add_mul,one_mul,Polynomial.coeff_add,Polynomial.coeff_natCast_mul,coeffX_coeff]
  ring

namespace Quartic
open Polynomial

def source (J : K) (L : Polynomial K) : Plane K :=
  x K^4*vertical (Polynomial.C J) - x K^2*vertical (2*Polynomial.C J*L) +
  x K^0*vertical (Polynomial.C J*L^2)

theorem source_eq (J : K) (L : Polynomial K) :
    source J L = MvPolynomial.C J*(x K^2-vertical L)^2 := by
  norm_num [source,map_ofNat]
  ring

theorem impossible [CharZero K] {P Q : Plane K} {J : K} {L : Polynomial K}
    (hp : Bound (axis 0) P 2) (hq : Bound (axis 0) Q 3)
    (ha : (coeffX P 2).natDegree = 8) (hb : (coeffX Q 3).natDegree = 12)
    (hd : (coeffX P 1).natDegree ≤ 8) (hl : L.natDegree = 1) (hj : J ≠ 0)
    (he : jac P Q = MvPolynomial.C J*(x K^2-vertical L)^2) : False := by
  have hs : ∀ i : ℕ, 3 < i → coeffX Q i = 0 := fun _ hi => hq.coeffX_zero (by omega)
  have ht : ∀ i : ℕ, 2 < i → coeffX P i = 0 := fun _ hi => hp.coeffX_zero (by omega)
  rw [← source_eq] at he
  have h := fun i => congrArg (fun f => coeffX f i) he
  have h₄ := h 4
  have h₃ := h 3
  have h₂ := h 2
  have h₁ := h 1
  have h₀ := h 0
  simp only [source,coeffX_add,coeffX_sub,coeffX_x_vertical] at h₀ h₁ h₂ h₃ h₄
  simp only [jac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_dx] at h₀ h₁ h₂ h₃ h₄
  norm_num [hs,ht] at h₀ h₁ h₂ h₃ h₄
  apply System.impossible (H := coeffX Q 2) (F := border P) (I := coeffX Q 1) (G := border Q)
    (A := coeffX P 2) (B := coeffX Q 3) (D := coeffX P 1) (J := J) (L := L)
  exact ⟨⟨ha,hb,hd,hl,hj,by linear_combination h₄,by linear_combination h₃,
    by linear_combination h₂⟩,by linear_combination h₁,by linear_combination h₀⟩

end Quartic
end J2
