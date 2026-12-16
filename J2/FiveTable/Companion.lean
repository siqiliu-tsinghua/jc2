module

public import J2.FiveTable.Normalize

/-! # A polynomial companion from the difference of the square and the cube -/

@[expose] public section
noncomputable section
namespace J2.FiveTable
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K}
    {J b z : K} {i j k m n : ℕ}

structure Companion (P Q W : Plane K) (b J : K) : Prop extends Frame P Q b J where
  lowW : Lower 96 W
  cap : Level (dir 1 1) W 120
  leftW : localJac 40 120 P W = 2*x K^96*Q
  rightW : localJac 60 120 Q W = 3*x K^96*P^2
  zero : read 96 W 0 0 = 0
  fourth : read 96 W 4 4 = 0
  eighth : read 96 W 8 8 = 0
  twelfth : read 96 W 12 12 = 0

theorem Ready.companion (h : Ready P Q b J) :
    Companion P Q (C J⁻¹*defect P Q) b J := by
  have hx : C J⁻¹*C J = (1:Plane K) := by rw [← map_mul,inv_mul_cancel₀ h.jn,map_one]
  have hj := h.jac
  refine ⟨h.toFrame,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((h.high.pow 2).sub (h.low.pow 3)).C_mul _
  · exact ((h.right.pow 2).sub (h.left.pow 3)).C_mul _
  · have he := localJac_pow 40 60 P Q 2
    have ht := localJac_pow 40 40 P P 3
    norm_num [hj,show localJac 40 40 P P = 0 by unfold localJac; ring] at he ht
    rw [localJac_C_mul,defect,localJac_sub,he,ht]
    linear_combination 2*x K^96*Q*hx
  · have he := localJac_pow 60 60 Q Q 2
    have ht := localJac_pow 60 40 Q P 3
    rw [localJac_swap 60 40,hj] at ht
    norm_num [show localJac 60 60 Q Q = 0 by unfold localJac; ring] at he ht
    rw [localJac_C_mul,defect,localJac_sub,he,ht]
    linear_combination 3*x K^96*P^2*hx
  · have he : border (defect P Q) = 0 := by
      rw [defect,map_sub,map_pow,map_pow,h.p,h.q,mul_pow,mul_pow,← pow_mul,← pow_mul,
        ← pow_mul,← pow_mul,sub_eq_zero]
    rw [(show At 96 0 0 0 96 by constructor <;> decide).read_eq,entry_scale,
      entry,← border_coeff,he,Polynomial.coeff_zero,mul_zero]
  · rw [(show At 96 4 4 20 80 by constructor <;> decide).read_eq,entry_scale,h.fourth,mul_zero]
  · rw [(show At 96 8 8 40 64 by constructor <;> decide).read_eq,entry_scale,h.eighth,mul_zero]
  rw [(show At 96 12 12 60 48 by constructor <;> decide).read_eq,entry_scale,h.twelfth,mul_zero]

end J2.FiveTable
