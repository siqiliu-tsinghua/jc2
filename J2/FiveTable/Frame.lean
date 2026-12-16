module

public import J2.Sixteen.Lower
public import J2.TwoTwentyFive.First.Normalize

/-! # The full table and output translations preserving the fivefold split -/

@[expose] public section
noncomputable section
namespace J2.FiveTable
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K}
    {J b z : K} {i j k m n : ℕ}

structure Frame (P Q : Plane K) (b J : K) : Prop where
  bn : b ≠ 0
  jn : J ≠ 0
  p : border P = Polynomial.X^32*(Polynomial.X+Polynomial.C b)^8
  q : border Q = Polynomial.X^48*(Polynomial.X+Polynomial.C b)^12
  low : Lower 32 P
  high : Lower 48 Q
  left : Level (dir 1 1) P 40
  right : Level (dir 1 1) Q 60
  jac : localJac 40 60 P Q = C J*x K^96

theorem frame [CharZero K] [IsAlgClosed K] {f L : Polynomial K}
    (h : Sixteen.Fifth P Q R U f L J (-b)) (hl : Level (dir 1 1) P 40) :
    Frame P Q b J := by
  refine ⟨neg_ne_zero.mp h.other,h.jn,?_,?_,h.tie.first,h.tie.second,hl,h.parent.second hl,h.equation⟩
  · simpa only [neg_neg] using h.shapeP
  rw [h.second,h.shape,mul_pow,← pow_mul,← pow_mul,map_neg,sub_neg_eq_add]

namespace Frame
variable (h : Frame P Q b J)
include h

theorem linear (u : K) : Frame P (Q-C u*(x K^20*P)) b J := by
  have hh : localJac 40 60 P (x K^20*P) = 0 := by
    have he := localJac_pad (show (40:ℤ) ≤ 60 by decide) 40 P P
    rw [show localJac 40 40 P P = 0 by unfold localJac; ring,mul_zero] at he
    exact he
  refine ⟨h.bn,h.jn,h.p,by simp [h.q],h.low,h.high.sub ?_,h.left,h.right.sub ?_,?_⟩
  · exact ((((bound_x K _).pow 20).mul h.low).C_mul u).mono (by decide)
  · exact ((((bound_x K _).pow 20).mul h.left).C_mul u).mono (by decide)
  rw [localJac_sub,localJac_C_mul,hh,mul_zero,sub_zero,h.jac]

omit h in
theorem constant (E : ℤ) (P : Plane K) (n : ℕ) : localJac E n P (x K^n) = 0 := by
  have hx : radial n (x K^n) = 0 := by
    rw [radial,Int.cast_natCast,scaled_diff_pow,pderiv_X_self,mul_one,sub_self]
  rw [localJac,hx,pderiv_pow,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]
  ring

theorem shiftP (u : K) : Frame (P-C u*x K^40) Q b J := by
  refine ⟨h.bn,h.jn,by simp [h.p],h.q,h.low.sub ?_,h.high,h.left.sub ?_,h.right,?_⟩
  · exact (((bound_x K _).pow 40).C_mul u).mono (by decide)
  · exact (((bound_x K _).pow 40).C_mul u).mono (by decide)
  rw [localJac_swap,localJac_sub,localJac_C_mul,show localJac 60 40 Q (x K^40) = 0 from constant 60 Q 40,
    mul_zero,sub_zero,
    localJac_swap,neg_neg,h.jac]

theorem shiftQ (u : K) : Frame P (Q-C u*x K^60) b J := by
  refine ⟨h.bn,h.jn,h.p,by simp [h.q],h.low,h.high.sub ?_,h.left,h.right.sub ?_,?_⟩
  · exact (((bound_x K _).pow 60).C_mul u).mono (by decide)
  · exact (((bound_x K _).pow 60).C_mul u).mono (by decide)
  rw [localJac_sub,localJac_C_mul,show localJac 40 60 P (x K^60) = 0 from constant 40 P 60,
    mul_zero,sub_zero,h.jac]

end Frame

end J2.FiveTable
