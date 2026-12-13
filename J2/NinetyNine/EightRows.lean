module

public import J2.NinetyNine.EightSmall

/-! # Three rows of the scaled bracket -/

@[expose] public section
noncomputable section
namespace J2.NinetyNine.Eight
open Polynomial Double.Cubic

variable {K : Type*} [Field K] {S T L : Plane K} {α : Family K} {J : K} {G : Polynomial K}

theorem combine (α : Family K) (u : ℤ) (f : Polynomial K) :
    M α*eulerOp u 3 f - N α*eulerOp 0 3 f = ode α u f := by
  simp only [M,N,D,ode,eulerOp,Int.cast_ofNat,Int.cast_zero]
  ring

local notation "A" => slice S 1
local notation "B" => slice S 0
local notation "U" => slice T 2
local notation "V" => slice T 1
local notation "W" => slice T 0
local notation "R" => (T^2-S*L)

namespace Small
variable (h : Small S T L α J G)
include h

theorem row (n : ℕ) :
    C J*(α.poly^22*slice (moveY G) n) =
      M α*slice (reduced 1 S T L) n - N α*slice (reduced 0 S T L) n := by
  have ht : right α J G =
      along (M α)*reduced 1 S T L - along (N α)*reduced 0 S T L := by
    rw [h.eqn,br_eq,br_eq]
    norm_num [reduced]
    ring
  have he := congrArg (fun P => slice P n) ht
  rw [right,slice_scale,slice_along_mul,slice_sub,slice_along_mul,slice_along_mul] at he
  exact he

variable [CharZero K]

theorem compare :
    rem2 A U V W = 0 ∧ rem1 A B U V W = 0 ∧
      C J*α.poly^22 = -3*ode α 13 (U^2*V) := by
  have h₄ := h.row 4
  have h₃ := h.row 3
  rw [(bound_moveY _).slice_zero (by decide),h.toBase.fourth,h.toBase.fourth] at h₄
  rw [(bound_moveY _).slice_zero (by decide),h.toBase.third,h.toBase.third] at h₃
  norm_num at h₄ h₃
  have h₂ : slice R 2 = 0 := by
    apply no_resonance (α := α) (u := 10) _ (by decide)
    rw [← combine]
    apply mul_left_cancel₀ (show (3:Polynomial K) ≠ 0 by norm_num)
    linear_combination -h₄
  have h₁ : slice R 1 = 0 := by
    apply no_resonance (α := α) (u := 11) _ (by decide)
    rw [← combine]
    apply mul_left_cancel₀ (show (3:Polynomial K) ≠ 0 by norm_num)
    linear_combination -h₃
  refine ⟨(h.toBase.r2).symm.trans h₂,(h.toBase.r1).symm.trans h₁,?_⟩
  have he := h.row 1
  rw [slice_moveY,h.toBase.first _ h₂ h₁,h.toBase.first _ h₂ h₁] at he
  norm_num at he
  rw [← combine]
  linear_combination he

end Small
end J2.NinetyNine.Eight
