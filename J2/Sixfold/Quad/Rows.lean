module

public import J2.Twisted.Rows

/-! # The three row equations for the split into two triples -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Quad
open Polynomial Twisted

variable {K : Type*} [Field K] {S T L : Plane K}
    {m : Polynomial K} {A B D : K}

def W (a b : ℕ) (p : Polynomial K) :=
  a*quad K*derivative p-b*derivative (quad K)*p

def J₀ (b c d : Polynomial K) := 6*(c*d)*W 1 1 b+3*c^2*W 2 3 c

structure Rows (b c d m : Polynomial K) (A B D : K) : Prop where
  an : A ≠ 0
  bn : B ≠ 0
  cap : m.natDegree ≤ 4
  top : C A = -6*W 2 7 (c*d)
  next : -2*C A*m = 6*W 1 4 (b*c^2-d^2)
  low : C A*m^2+(quad K)^4*(C B*X+C D) = J₀ b c d

theorem op_slice (h : Polynomial K) (E : ℤ) (P : Plane K) (i : ℕ) :
    slice (op h E P) i = E*derivative h*slice P i-h*derivative (slice P i) := by
  rw [op,slice_sub,mul_assoc,slice_int,slice_along_mul,slice_along_mul,slice_dx,mul_assoc]

theorem br_slice (h : Polynomial K) (E F : ℤ) (P Q : Plane K) (n : ℕ) :
    slice (br h E F P Q) n =
      ∑ j ∈ Finset.range (n+1),
       ((E*derivative h*slice P j-h*derivative (slice P j)) *
         ((↑(n-j:ℕ)+1:Polynomial K)*slice Q (n-j+1)) -
        ((j+1:Polynomial K)*slice P (j+1)) *
         (F*derivative h*slice Q (n-j)-h*derivative (slice Q (n-j)))) := by
  simp only [br,slice_sub,slice_mul,op_slice,slice_dy,Finset.sum_sub_distrib]

local notation "b" => slice S 0
local notation "c" => slice T 1
local notation "d" => slice T 0
local notation "R" => (T^2-S*L)

variable (h : Small S T L 2 (quad K) m A B D)
include h

theorem ell : slice L 0 = c^2 := by
  have he := h.hr.slice_zero (j := 2) (by decide)
  have ht : slice T 2 = 0 := h.ht.slice_zero (by decide)
  have hl (i : ℕ) (hi : 0 < i) : slice L i = 0 := h.hl.slice_zero (by omega)
  rw [sq,slice_sub,slice_mul,slice_mul] at he
  norm_num [Finset.sum_range_succ,ht,hl 1 (by decide),hl 2 (by decide),h.monic.top] at he
  linear_combination -he

theorem r₀ : slice R 0 = d^2-b*c^2 := by
  rw [sq T,slice_sub,slice_mul,slice_mul]
  norm_num [Finset.sum_range_succ,ell h]; ring

theorem r₁ : slice R 1 = 2*c*d := by
  have hl : slice L 1 = 0 := h.hl.slice_zero (by decide)
  have hs : slice S 1 = 0 := h.next
  rw [sq T,slice_sub,slice_mul,slice_mul]
  norm_num [Finset.sum_range_succ,hl,hs]; ring

theorem rows : Rows b c d m A B D := by
  have ht (i : ℕ) (hi : 2 ≤ i) : slice T i = 0 := h.ht.slice_zero (by omega)
  have hl (i : ℕ) (hi : 1 ≤ i) : slice L i = 0 := h.hl.slice_zero (by omega)
  have hr (i : ℕ) (hi : 2 ≤ i) : slice R i = 0 := h.hr.slice_zero (by omega)
  have hs : slice S 1 = 0 := h.next
  have hs' : slice S 3 = 0 := h.monic.bound.slice_zero (by decide)
  have he (i : ℕ) := congrArg (fun P => slice P i) h.equation
  have h₂ := he 2
  have h₁ := he 1
  have h₀ := he 0
  simp only [rhs₂,rhs₁,rhs₀,slice_scale,slice_sub] at h₂ h₁ h₀
  simp only [br_slice] at h₂ h₁ h₀
  norm_num [Finset.sum_range_succ] at h₂ h₁ h₀
  simp (disch := decide) only [ht,hl,hr,hs,hs',h.monic.top,r₀ h,r₁ h,ell h] at h₂ h₁ h₀
  refine ⟨h.an,h.bn,h.cap rfl quad_degree,?_,?_,?_⟩
  · norm_num [W,derivative_mul,map_ofNat] at h₂ ⊢
    linear_combination h₂
  · norm_num [W,derivative_mul,derivative_pow,map_ofNat] at h₁ ⊢
    linear_combination h₁
  · norm_num [W,J₀,derivative_mul,derivative_pow,map_ofNat] at h₀ ⊢
    linear_combination h₀

end J2.Sixfold.Quad
