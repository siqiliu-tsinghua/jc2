module

public import J2.GD.Orders
public import J2.GD.Positive.Character

/-! # Dividing a clock by a squarefree boundary -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {m n : ℕ} {f S : Polynomial K} {c : K}

/-- At simple roots the boundary divides its clock. Cancelling the boundary
leaves a constant bracket and subtracts one from the exponent. -/
theorem Clock.simple_bracket (h : Clock (m+n) n f S c)
    (hd : 1 < f.natDegree) (hs : ∀ z : K, f.rootMultiplicity z ≤ 1) :
    ∃ T, T ≠ 0 ∧ m*f.natDegree = n*T.natDegree ∧
      theta m n f T = C c*X := by
  have hdv : f ∣ S := by
    apply dvd_of_orders h.nz
    intro z
    by_cases hz : f.IsRoot z
    · have hp := (rootMultiplicity_pos h.nonzero).mpr (h.at_root hz).1
      exact (hs z).trans hp
    · rw [rootMultiplicity_eq_zero hz]
      exact Nat.zero_le _
  obtain ⟨T,rfl⟩ := hdv
  have hn := right_ne_zero_of_mul h.nonzero
  have hd' := natDegree_mul h.nz hn
  refine ⟨T,hn,?_,?_⟩
  · have hu := h.degree (by omega) (by omega)
    rw [hd',add_mul,mul_add] at hu
    omega
  · have he := h.eqn
    rw [derivative_mul,Nat.cast_add] at he
    rw [theta_eq]
    apply mul_left_cancel₀ h.nz
    linear_combination X*he

end J2
