module

public import J2.Axis378.Rows

/-! # Removal of the penultimate horizontal coefficient -/

@[expose] public section
noncomputable section
namespace J2.Axis378
open Residue Poles
open scoped Classical

open IntegralAxis IntegralThree TwoRoots MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T : Plane K} {f g A B R : Polynomial K}
    {z a b c d u v w J : K} {i j m n k e : ℕ}

variable {D : Plane K}

theorem Rows.first (h : Rows F U V D) (hl : 10 ≤ i) :
    2*entry U i 0 + 10*entry V i 1 = 16*entry D i 0 := by
  by_cases hr : i ≤ 13
  · exact h.ten hl hr
  obtain ⟨a,b,c,_⟩ := h.stop (by omega : 13 < i)
  rw [a,b,c]
  ring

theorem Rows.second (h : Rows F U V D) (hl : 10 ≤ i) :
    10*entry F 2 10*entry V i 0 - entry F 2 9*entry V i 1 -
      entry F 1 9*(entry U (i+1) 0 + entry V (i+1) 1) = 0 := by
  by_cases hr : i ≤ 13
  · linear_combination h.nine hl hr - entry F 2 9*h.first hl -
      entry F 1 9*h.first (by omega : 10 ≤ i+1)
  obtain ⟨_,b,_,d⟩ := h.stop (by omega : 13 < i)
  obtain ⟨a',b',_⟩ := h.stop (by omega : 13 < i+1)
  rw [d,b,a',b']
  ring

def high (F : Plane K) := 20*entry F 2 10*entry F 2 8 - 9*entry F 2 9^2
def mid (F : Plane K) := 20*entry F 2 10*entry F 1 8 - 18*entry F 1 9*entry F 2 9
def low (F : Plane K) := 20*entry F 2 10*entry F 0 8 - 9*entry F 1 9^2

theorem Rows.combine (h : Rows F U V D) (hl : 10 ≤ i) (hr : i ≤ 13) :
    2*high F*entry V i 1 + mid F*(entry U (i+1) 0+2*entry V (i+1) 1) +
      2*low F*(entry U (i+2) 0+entry V (i+2) 1) =
        20*entry F 2 10*entry F 3 7*defect U V D (i-1) := by
  unfold high mid low
  linear_combination -20*entry F 2 10*(h.eight hl hr - entry F 2 8*h.first hl -
    entry F 1 8*h.first (by omega : 10 ≤ i+1) - entry F 0 8*h.first (by omega : 10 ≤ i+2)) +
    18*entry F 2 9*h.second hl + 18*entry F 1 9*h.second (by omega : 10 ≤ i+1)

theorem Rows.last [CharZero K] (h : Rows F U V D) :
    entry U 13 0 = 3*entry D 13 0 ∧ entry V 13 1 = entry D 13 0 := by
  have h₁ := h.first (by decide : 10 ≤ 13)
  have h₂ := h.flow.divergence 13 0
  norm_num at h₂
  constructor
  · linear_combination (1/128:K)*(10*h₂ - h₁)
  linear_combination (1/128:K)*(13*h₁ - 2*h₂)

end J2.Axis378
