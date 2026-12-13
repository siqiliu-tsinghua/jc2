module

public import J2.Double.Rows

/-! # Cubic approximate square root -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Double.Cubic

variable {K : Type*} [Field K] {S T L : Plane K} {d γ i j t : ℕ}
  {G : Polynomial K} {J : K}

def rem2 (A U V W : Polynomial K) := V^2+2*U*W-A*U^2
def rem1 (A B U V W : Polynomial K) := 2*V*W-2*A*U*V-B*U^2
def rem0 (B U V W : Polynomial K) := W^2-2*B*U*V

local notation "A" => slice S 1
local notation "B" => slice S 0
local notation "U" => slice T 2
local notation "V" => slice T 1
local notation "W" => slice T 0
local notation "R" => (T^2-S*L)

/-- Common cubic data independent of the right hand side of the bracket. -/
structure Base (S T L : Plane K) : Prop where
  monic : MonicY S 3
  next : slice S 2 = 0
  ht : Bound (axis 1) T 2
  hl : Bound (axis 1) L 1
  hr : Bound (axis 1) (T^2-S*L) 2

def reduced (d : ℕ) (S T L : Plane K) :=
  MvPolynomial.C (3:K)*(localJac (2*d) (3*d) T L - localJac d (4*d) S (T^2-S*L))

namespace Base
variable (h : Base S T L)
include h

theorem s_top : slice S 3 = 1 := h.monic.top
theorem s_high {n : ℕ} (hn : 3 < n) : slice S n = 0 := h.monic.bound.slice_zero (by omega)
theorem t_high {n : ℕ} (hn : 3 ≤ n) : slice T n = 0 := h.ht.slice_zero (by omega)
theorem l_high {n : ℕ} (hn : 3 ≤ n+1) : slice L n = 0 := h.hl.slice_zero (by omega)
theorem r_high {n : ℕ} (hn : 3 ≤ n) : slice (T^2-S*L) n = 0 := h.hr.slice_zero (by omega)

omit h in
theorem row (d n : ℕ) (S T L : Plane K) :
    slice (reduced d S T L) n = C (3:K)*(slice (localJac (2*d) (3*d) T L) n -
      slice (localJac d (4*d) S (T^2-S*L)) n) := by
  rw [reduced,slice_scale,slice_sub]

theorem s2 : slice S 2 = 0 := h.next

theorem ell1 : slice L 1 = U^2 := by
  have he := h.r_high (n := 4) (by decide)
  rw [sq,slice_sub,slice_mul,slice_mul] at he
  norm_num [Finset.sum_range_succ] at he
  simp (disch := decide) only [h.t_high,h.l_high,h.s_high,h.s_top] at he
  linear_combination -he

theorem ell0 : slice L 0 = 2*U*V := by
  have he := h.r_high (n := 3) (by decide)
  rw [sq,slice_sub,slice_mul,slice_mul] at he
  norm_num [Finset.sum_range_succ] at he
  simp (disch := decide) only [h.t_high,h.l_high,s2 h,h.s_top] at he
  linear_combination -he

theorem r2 : slice R 2 = rem2 A U V W := by
  rw [sq T,slice_sub,slice_mul,slice_mul]
  norm_num [Finset.sum_range_succ,s2 h,h.l_high (n := 2) (by decide),ell1 h,rem2]
  ring

theorem r1 : slice R 1 = rem1 A B U V W := by
  rw [sq T,slice_sub,slice_mul,slice_mul]
  norm_num [Finset.sum_range_succ,ell1 h,ell0 h,rem1]
  ring

theorem r0 : slice R 0 = rem0 B U V W := by
  rw [sq T,slice_sub,slice_mul,slice_mul]
  norm_num [Finset.sum_range_succ,ell0 h,rem0]
  ring

theorem fourth (d : ℕ) :
    slice (reduced d S T L) 4 = 3*eulerOp (10*d) 3 (slice R 2) := by
  have e := row d 4 S T L
  norm_num [slice_bracket,Finset.sum_range_succ,map_ofNat] at e
  simp (disch := decide) only [h.t_high,h.l_high,h.s_high,h.s_top,h.r_high] at e
  unfold eulerOp
  simp at e
  push_cast
  linear_combination e

theorem third (d : ℕ) :
    slice (reduced d S T L) 3 = 3*eulerOp (11*d) 3 (slice R 1) := by
  have e := row d 3 S T L
  norm_num [slice_bracket,Finset.sum_range_succ,map_ofNat] at e
  simp (disch := decide) only [h.t_high,h.l_high,h.s_high,h.s_top,h.r_high,s2 h] at e
  unfold eulerOp
  simp at e
  push_cast
  linear_combination e

theorem second (d : ℕ) (h₂ : slice R 2 = 0) (h₁ : slice R 1 = 0) :
    slice (reduced d S T L) 2 = -3*eulerOp (4*d) 1 (U^3-3*rem0 B U V W) := by
  have e := row d 2 S T L
  norm_num [slice_bracket,Finset.sum_range_succ,map_ofNat] at e
  simp (disch := decide) only [h.t_high,h.l_high,h.s_top,h.r_high,h₂,h₁,r0 h,ell1 h] at e
  unfold eulerOp
  norm_num [derivative_pow,map_ofNat] at e ⊢
  linear_combination e

theorem first (d : ℕ) (h₂ : slice R 2 = 0) (h₁ : slice R 1 = 0) :
    slice (reduced d S T L) 1 = -3*eulerOp (13*d) 3 (U^2*V) := by
  have e := row d 1 S T L
  norm_num [slice_bracket,Finset.sum_range_succ,map_ofNat] at e
  simp (disch := decide) only [h.l_high,s2 h,h₂,h₁,ell1 h,ell0 h] at e
  unfold eulerOp
  norm_num [derivative_pow,derivative_mul,map_ofNat] at e ⊢
  linear_combination e

end Base

variable (h : Small d 3 γ i j t S T L G J)
include h

theorem base : Base S T L := ⟨h.monic,h.next,h.ht,h.hl,h.hr⟩

theorem row_reduced (n : ℕ) :
    C J*(X^i*slice (moveY G^j) n) = slice (reduced d S T L) n := by
  rw [Base.row]
  exact h.row n

theorem s2 : slice S 2 = 0 := Base.s2 (base h)

theorem ell1 : slice L 1 = U^2 := Base.ell1 (base h)

theorem ell0 : slice L 0 = 2*U*V := Base.ell0 (base h)

theorem r2 : slice R 2 = rem2 A U V W := Base.r2 (base h)

theorem r1 : slice R 1 = rem1 A B U V W := Base.r1 (base h)

theorem r0 : slice R 0 = rem0 B U V W := Base.r0 (base h)

theorem fourth :
    C J*(X^i*slice (moveY G^j) 4) = 3*eulerOp (10*d) 3 (slice R 2) :=
  (row_reduced h 4).trans (Base.fourth (base h) d)

theorem third :
    C J*(X^i*slice (moveY G^j) 3) = 3*eulerOp (11*d) 3 (slice R 1) :=
  (row_reduced h 3).trans (Base.third (base h) d)

theorem second (h₂ : slice R 2 = 0) (h₁ : slice R 1 = 0) :
    C J*(X^i*slice (moveY G^j) 2) = -3*eulerOp (4*d) 1 (U^3-3*rem0 B U V W) :=
  (row_reduced h 2).trans (Base.second (base h) d h₂ h₁)

theorem first (h₂ : slice R 2 = 0) (h₁ : slice R 1 = 0) :
    C J*(X^i*slice (moveY G^j) 1) = -3*eulerOp (13*d) 3 (U^2*V) :=
  (row_reduced h 1).trans (Base.first (base h) d h₂ h₁)

end J2.Double.Cubic
