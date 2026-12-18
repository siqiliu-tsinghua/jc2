module

public import J2.Twenty345.Variation.Amount
public import J2.MomentOrder.Stable
public import J2.Residue.Multiplier

/-! # Tracking the first row through an arbitrary sequence of local translations -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {A B p q W : K[X]}
  {J u v a b c z : K} {P Q U V G H R : Plane K} {m i n : ℕ}

open MvPolynomial (pderiv)
omit [CharZero K] in
theorem first_shift (P : Plane K) (u : K) (hi : 0 < i) :
    coeffX (subst (x K) (shiftY i u) P) 1 =
      coeffX P 1+derivative (border P)*C (if i = 1 then u else 0) := by
  have hp : border (pderiv 0 (shiftY i u)) = C (if i = 1 then u else 0) := by
    rw [border_dx,shiftY,coeffX_add]
    have hy : coeffX (y K) 1 = 0 := by rw [← border_dx];simp [y]
    rw [hy,zero_add,mul_comm,← vertical_C,coeffX_x_vertical]
    by_cases he : i = 1
    · simp [he]
    · simp [he,Ne.symm he]
  rw [← border_dx,pderiv_subst,map_add,map_mul,map_mul,hp,
    show pderiv 0 (x K) = 1 by simp [x],
    border_subst,border_subst,border_dx,border_dy]
  simp [shiftY,hi.ne']

omit [CharZero K] in
theorem moves {r s d k : ℕ} (path : Shifts r s d k P Q U V) :
    ∃ α T, Carry P Q U V α T ∧
      coeffX U 1 = coeffX P 1+derivative (border P)*C α := by
  induction path with
  | refl =>
    refine ⟨0,0,?_,by simp⟩
    intro G m N i v _ h
    simpa using h
  | @push U V H j z p t _ _ _ ih =>
    obtain ⟨α,T,h,hp⟩ := ih
    let S := subst (x K) (shiftY j z) T
    let β := (if j = 1 then z else 0)+α
    obtain ⟨L,he⟩ : ∃ L, shiftY j z+MvPolynomial.C α*x K+x K^2*S =
        y K+MvPolynomial.C β*x K+x K^2*L := by
      rcases (show 1 ≤ j from t.ap).eq_or_lt with hj|hj
      · exact ⟨S,by simp [β,shiftY,← hj]; ring⟩
      exact ⟨S+MvPolynomial.C z*x K^(j-2),by
        simp only [β,ite_eq_right hj.ne',zero_add]
        rw [shiftY,show x K^j = x K^(j-2)*x K^2 by rw [← pow_add,Nat.sub_add_cancel hj]]
        ring⟩
    refine ⟨β,L,?_,?_⟩
    · intro G m N i v hm hv
      have hw := (h hm hv).shift hm t.ap z
      rw [map_mul,subst_subst,subst_x,map_add,map_add,subst_y,map_mul,subst_C,subst_x,
        map_mul,map_pow,subst_x,he] at hw
      exact hw
    · rw [first_shift _ _ t.ap,hp,p.border_eq.1]
      simp only [β,map_add]
      ring

omit [CharZero K] in
theorem later (h : Carry P Q U V a H) (b : K) :
    ∃ T, Carry P Q (subst (x K) (shiftY 2 b) U) (subst (x K) (shiftY 2 b) V) a T := by
  let S := subst (x K) (shiftY 2 b) H
  refine ⟨S+MvPolynomial.C b,?_⟩
  intro G m N i v hm hv
  have hw := (h hm hv).shift hm (by decide : 0 < 2) b
  rw [map_mul,subst_subst,subst_x,map_add,map_add,subst_y,map_mul,subst_C,subst_x,
    map_mul,map_pow,subst_x] at hw
  rw [show shiftY 2 b+MvPolynomial.C a*x K+x K^2*S =
      y K+MvPolynomial.C a*x K+x K^2*(S+MvPolynomial.C b) by rw [shiftY];ring] at hw
  exact hw

end J2.Twenty345.Variation
