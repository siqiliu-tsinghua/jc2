module

public import J2.Octuple363.Input
public import J2.Octuple363.Exclude

/-! # Excluding the octuple root of the degree 363 track -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem Board.exclude {b J : K} (h : Board P Q b J) : False := by
  obtain ⟨T,ht,h₁,h₂⟩ := h.scheme
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 59)
  obtain ⟨R,hr,ha,hc⟩ := ht.project h₁ h₂ A
  have hx := Verify.separator hr ha
  exact Verify.excluded (hr.resize (R 0 1 0)⁻¹ 1)
    (by rw [resize_at,pow_one,pow_zero,mul_one,mul_inv_cancel₀ hx])
    (hc.resize (inv_ne_zero hx) one_ne_zero)

theorem exclude (g : Routed P Q H z 7 11 24 9 24 9 3 1 3 2 8 ⟨24,3,[]⟩) : False := by
  obtain ⟨U,V,b,J,h⟩ := board g.toBranch
  exact h.exclude

end J2.Octuple363
