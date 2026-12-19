module

public import J2.ThreeEightyFour.AtlasTail

/-! # List the remaining coefficients of the three quartics -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

variable {q r₀ e₀ : K}

def baseF (K : Type*) [Field K] := x K^2*(y K*(1-y K))
def baseY (w b : K) := C w*(x K^2*(y K-1))+C b*(x K*y K^3)
def baseV (w b : K) := -(C (w^2)*x K^2)-(C (b^2)*y K^4)

theorem NormalFaces.free_f (h : NormalFaces F Y V D q w b) :
    ∃ r b a c d f g, F = baseF K+tail7 r b a c d f g := by
  apply two_faces h.f h.f₂
  · rw [baseF,show x K^2*(y K*(1-y K))- -(x K^2*y K^2) = x K^2*y K by ring]
    exact ((tx K).bound.pow 2).mul (bound_y K _)
  · rw [baseF,sub_self]
    exact bound_zero _ _

theorem NormalFaces.free_g (h : NormalFaces F Y V D q w b) :
    ∃ r i j k t m n, Y = baseY w b+tail7 r i j k t m n := by
  apply two_faces h.g h.g₂
  · rw [baseY,add_sub_cancel_right]
    have ht : Bound (dir 1 1) (1:Plane K) 1 := by
      simpa using (bound_C (dir 1 1) (1:K)).mono (by decide : (0:ℤ) ≤ 1)
    exact (((tx K).bound.pow 2).mul ((bound_y K _).sub ht)).C_mul _
  · rw [baseY,add_sub_cancel_left]
    exact ((bound_x K _).mul ((bound_y K _).pow 3)).C_mul _

theorem NormalFaces.free_h (h : NormalFaces F Y V D q w b) :
    ∃ r o O a d f g, V = baseV w b+tail7 r o O a d f g := by
  apply two_faces h.h h.h₂
  · rw [baseV,sub_neg_eq_add,sub_add_cancel,← neg_mul,← map_neg]
    exact (((tx K).bound.pow 2).C_mul _).mono (by decide)
  · rw [baseV,sub_sub_cancel_left,← neg_mul,← map_neg]
    exact (((bound_y K (axis 0)).pow 4).C_mul _).mono (by decide)

end J2.ThreeEightyFour.Atlas
