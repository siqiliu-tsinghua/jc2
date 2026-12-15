module

public import J2.Octic.Border
public import J2.Approx.WeightedLift

/-! # Lifting the monic quadratic through order seven -/

@[expose] public section
noncomputable section
namespace J2.Octic
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

/-- At the two roots the residue of a first error below order seven is
divisible by the cube of the corresponding linear factor. -/
theorem lift (h : Normal P Q) :
    ∃ (S : Plane K) (z : K), z ≠ 0 ∧
      border S = Polynomial.X*(Polynomial.X-Polynomial.C z) ∧
      Bound (dir 1 2) S 4 ∧ x K^7 ∣ P-S^4 ∧
      Starts (Residue.center z P) 4 ∧ Starts (Residue.center z Q) 5 := by
  obtain ⟨z,hz,hp,hs,ht⟩ := roots h
  have h₀ : Polynomial.X*(Polynomial.X-Polynomial.C z) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)
  have hd : (Polynomial.X*(Polynomial.X-Polynomial.C z)).natDegree = 2 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)]
    simp
  obtain ⟨S,he,hb,hS⟩ := Approx.lift_bounded (by decide) h₀ hd hp (by decide : (0:ℤ) ≤ 2)
    h.left.high (l := 7) (fun hk hr => test h hk hr hz hs ht)
  exact ⟨S,z,hz,he,hb,hS,hs,ht⟩

end J2.Octic
