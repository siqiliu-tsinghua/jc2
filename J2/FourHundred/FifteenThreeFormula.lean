module

public import J2.FourHundred.FifteenThreePowers

/-! # The two odd coefficients of the complete comparison polynomial -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

variable {A B D E F : K[X]}

theorem Input.slot_11 (h : Input U A B D E F) (a b v w u : K) :
    6561*coeffX (model U a b v w u) 11 =
      sumSix 5 A B D E F 11 +
      C a*X^1*sumSix 4 A B D E F 9 +
      C b*X^2*sumSix 3 A B D E F 7 +
      C v*X^3*sumSix 2 A B D E F 5 +
      C w*X^4*sumSix 1 A B D E F 3 +
      C u*X^5*sumSix 0 A B D E F 1 := by
  have add (z : K) (i j : ℕ) (he : 2*i+j = 11) :
      6561*(C z*coeffX (FifteenThree.part U i) 11) = C z*X^i*sumSix (5-i) A B D E F j := by
    rw [mul_left_comm,h.part he,mul_assoc]
  simp only [model,coeffX_add,coeffX_scale,mul_add]
  rw [h.part (i:=0) (j:=11) rfl,pow_zero,one_mul,
      add a 1 9 rfl,
      add b 2 7 rfl,
      add v 3 5 rfl,
      add w 4 3 rfl,
      add u 5 1 rfl]

theorem Input.slot_13 (h : Input U A B D E F) (a b v w u : K) :
    6561*coeffX (model U a b v w u) 13 =
      sumSix 5 A B D E F 13 +
      C a*X^1*sumSix 4 A B D E F 11 +
      C b*X^2*sumSix 3 A B D E F 9 +
      C v*X^3*sumSix 2 A B D E F 7 +
      C w*X^4*sumSix 1 A B D E F 5 +
      C u*X^5*sumSix 0 A B D E F 3 := by
  have add (z : K) (i j : ℕ) (he : 2*i+j = 13) :
      6561*(C z*coeffX (FifteenThree.part U i) 13) = C z*X^i*sumSix (5-i) A B D E F j := by
    rw [mul_left_comm,h.part he,mul_assoc]
  simp only [model,coeffX_add,coeffX_scale,mul_add]
  rw [h.part (i:=0) (j:=13) rfl,pow_zero,one_mul,
      add a 1 11 rfl,
      add b 2 9 rfl,
      add v 3 7 rfl,
      add w 4 5 rfl,
      add u 5 3 rfl]

end J2.FourHundred.FifteenThree
