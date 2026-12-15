module

public import J2.Octic.Turn

/-! # The complete Jacobian source in the reversed chart -/

@[expose] public section
noncomputable section
namespace J2.Octic
open Polynomial Twisted

variable {K : Type*} [Field K] {P Q S : Plane K} {z : K}
  {a b c d e l s w : Polynomial K}

open TwoTwentyFour.Seventh (turn_jac TopSource)

def Strong (P Q : Plane K) :=
  ∃ (j A B : K) (D : Polynomial K), j ≠ 0 ∧ A ≠ 0 ∧
    jac P Q = MvPolynomial.C j * (1 + MvPolynomial.C B*x K +
      MvPolynomial.C A*x K*(x K^3*y K + along D)^2)

theorem Strong.move (h : Strong P Q) (m : Polynomial K) :
    Strong (moveBy m P) (moveBy m Q) := by
  obtain ⟨j,A,B,D,hj,hA,he⟩ := h
  refine ⟨j,A,B,D-X^3*m,hj,hA,?_⟩
  rw [moveBy,jac_subst,show jac (x K) (moveY m) = 1 by simp [moveY,jac,along_dy,x,y],
    mul_one,he]
  simp only [map_mul,map_add,map_one,map_pow,map_sub,subst_C,subst_x,subst_y,subst_along,
    moveY,along_X]
  ring

theorem Strong.top (h : Strong P Q) : ∃ J : K, J ≠ 0 ∧ TopSource P Q J := by
  obtain ⟨j,A,B,D,hj,hA,he⟩ := h
  let U := C j*(1+C B*X+C A*X*D^2)
  let V := C j*C A*2*X^4*D
  have hh : jac P Q = along (C (j*A)*X^7) * y K^2 + along V * y K^1 + along U := by
    rw [he]
    simp only [U,V,map_add,map_mul,map_pow,map_ofNat,map_one,along_X,along_C]
    ring
  refine ⟨j*A,mul_ne_zero hj hA,?_,?_⟩
  · rw [hh]
    exact ((along_term_bound _ _).add ((along_term_bound _ _).mono (by decide))).add
      ((along_bound _).mono (by decide))
  · rw [hh]
    simp only [slice_add,slice_along_term,slice_along]
    simp

theorem Strong.border_ne (h : Strong P Q) : (border (jac P Q)).coeff 0 ≠ 0 := by
  obtain ⟨j,A,B,D,hj,hA,he⟩ := h
  simp [he,hj]

open Sixfold.Last in
theorem strong (h : Normal P Q) : Strong (rev 16 P) (rev 20 Q) := by
  obtain ⟨j,A,B,t,c,d,hn,hA,he⟩ := h.source
  let D := -Polynomial.C t + Polynomial.C c * X + Polynomial.C d * X^2
  have hx (n : ℕ) : Bound (dir 1 2) (x K^n) n := by
    simpa using (bound_x K (dir 1 2)).pow n
  have ht : Bound (dir 1 2) (drift t c d) 5 := by
    refine ((((bound_y _ _).mono (by decide)).sub ((hx 5).C_mul _)).add ?_).add ?_
    · exact ((hx 4).C_mul _).mono (by decide)
    · exact ((hx 3).C_mul _).mono (by decide)
  have ht' : rev 5 (drift t c d) = x K^3*y K + along D := by
    have hu (k : ℕ) (q : K) :
        rev 5 (MvPolynomial.C q*x K^k) = MvPolynomial.C q*x K^(5-k) :=
      (reindex_C_mul _ _ _ _ _).trans (congrArg _ (turn_power 5 k))
    have hv : rev 5 (y K) = x K^3*y K := turn_y 5
    unfold rev at *
    rw [drift,map_add,map_add,map_sub,hv,hu,hu,hu]
    norm_num [D]
    ring
  have h₁ : rev 34 (x K^22*drift t c d^2) = x K^2*(x K^3*y K+along D)^2 := by
    have hh : Bound (dir 1 2) (x K^22) 24 := (hx 22).mono (by decide)
    exact (hh.reindex_mul (ht.pow 2) 1).trans (congrArg₂ (· * ·)
      (turn_power 24 22) ((ht.reindex_pow 1 2).trans (congrArg (· ^ 2) ht')))
  have h₂ : rev 34 (x K^33) = x K := by simpa using turn_power (K := K) 34 33
  have h₃ : rev 34 (x K^32) = x K^2 := turn_power 34 32
  refine ⟨j,A,B,D,hn,hA,?_⟩
  apply mul_left_cancel₀ (show x K ≠ 0 by exact MvPolynomial.X_ne_zero _)
  have hh : x K * jac (rev 16 P) (rev 20 Q) = rev 34 (localJac 16 20 P Q) :=
    turn_jac (E := 16) (F := 20) h.left.high h.right.high
  unfold rev at hh h₁ h₂ h₃ ⊢
  rw [hh,he,reindex_C_mul,map_add,map_add,reindex_C_mul,reindex_C_mul,h₁,h₂,h₃]
  ring

end J2.Octic
