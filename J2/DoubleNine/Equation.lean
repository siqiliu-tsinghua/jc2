module

public import J2.DoubleNine.Regular

/-! # The remaining bracket divided by the square at the origin -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K]
    {P Q T E W D : Plane K} {L f : K[X]} {a b c d j : K}

omit [CharZero K] in
theorem Expansion.row (h : Expansion P Q T E W f)
    (hd : remainder P Q T a b c = x K^10*D)
    (hw : border W = C j*X^2) :
    3*f^2*(3*f*derivative (border D)-2*derivative f*border D) +
      4*border E*(4*border E*derivative f-3*derivative (border E)*f) =
      C (3*j)*X^2 := by
  have he := h.bracket a b c
  rw [hd,show localJac 9 12 P (x K^10*D) = x K^10*localJac 9 2 P D from
    localJac_pad (by decide : (2:ℤ) ≤ 12) 9 P D] at he
  have hi := congrArg border (mul_left_cancel₀
    (pow_ne_zero 10 (show x K ≠ 0 from MvPolynomial.X_ne_zero _)) he)
  rw [border_localJac,h.first,derivative_pow] at hi
  norm_num [border_localJac,h.root,hw,map_ofNat] at hi
  rw [map_mul,map_ofNat]
  linear_combination hi

structure Equation (L U A : K[X]) (j : K) : Prop where
  nz : j ≠ 0
  small : U.natDegree ≤ 3
  van : A.eval 0 = 0
  eqn : 3*L^2*(3*(X*L)*derivative A-2*(L+X*derivative L)*A) +
    4*U*((L+4*X*derivative L)*U-3*X*L*derivative U) = C j

theorem Model.equation [IsAlgClosed K] (h : Model P Q L c d) :
    ∃ (U A : K[X]) (j : K), Equation L U A j := by
  obtain ⟨T,ht,hb,E,he⟩ := h.lift
  obtain ⟨W,j,hj,hj',hw⟩ := h.source
  obtain ⟨u,v,hu,hv,huv,hl⟩ := h.marks
  obtain ⟨hm,hdeg,hz,_,_⟩ := cubic hu hv huv hl
  have g : Expansion P Q T E W (X*L) :=
    ⟨hm.ne_zero,hdeg,hz,ht,h.top,h.next,he,hj'⟩
  obtain ⟨a,b,k,D,hd⟩ := g.reduced
  obtain ⟨hp,hq⟩ := h.starts hm.ne_zero hz
  simp [center] at hp hq
  obtain ⟨hE,hD⟩ := regular h hp hq he hd
  obtain ⟨U,hU⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans hE)
  refine ⟨U,border D,3*j,mul_ne_zero (by norm_num) hj,?_,hD,?_⟩
  · obtain ⟨hs,_⟩ := degrees h.left.degree h.right.degree hb he hd
    by_cases hn : U = 0
    · simp [hn]
    rw [hU,natDegree_mul X_ne_zero hn,natDegree_X] at hs
    omega
  have hr := g.row hd hw
  rw [hU,derivative_mul,derivative_mul,derivative_X] at hr
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := K)))
  linear_combination hr

end J2.DoubleNine
