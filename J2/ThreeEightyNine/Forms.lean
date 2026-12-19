module

public import J2.ThreeEightyNine.Place
public import J2.ThreeEightyNine.Gap

/-! # The equations and first nonzero weighted residue of a triple point -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Triples
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V W G : Plane K} {f g F S : K[X]} {x₁ x₂ x₃ a b c d e p q r s u v w z J : K} {i j : ℕ}

open Triple364

structure Shape (f g : K[X]) (u J : K) : Prop where
  unit : u ≠ 0
  jn : J ≠ 0
  fd : f.natDegree = 15
  gd : g.natDegree = 21
  left : f.coeff 15 = u^5
  right : g.coeff 21 = u^7
  first : ∀ i, i ≠ 0 → i ≠ 5 → i ≠ 10 → i ≠ 15 → f.coeff i = 0
  second : ∀ i, i ≠ 1 → i ≠ 6 → i ≠ 11 → i ≠ 16 → i ≠ 21 → g.coeff i = 0
  jac : Triple364.cross 5 7 f g = C (5*J)*X^1

set_option maxHeartbeats 2200000 in
omit [IsAlgClosed K] in
theorem Shape.angle (h : Shape f g u J)
    (ha : f.coeff 10 = u^5*a)
    (hb : f.coeff 5 = u^5*b)
    (hc : f.coeff 0 = u^5*c)
    (hp : g.coeff 16 = u^7*p)
    (hq : g.coeff 11 = u^7*q)
    (hr : g.coeff 6 = u^7*r)
    (hs : g.coeff 1 = u^7*s) :
    Triple364.Angle a b c p q r s ∧ u^12*c*s = J := by
  have he := h.jac
  have e1 := congrArg (fun t => coeff t 31) he
  have e2 := congrArg (fun t => coeff t 26) he
  have e3 := congrArg (fun t => coeff t 21) he
  have e4 := congrArg (fun t => coeff t 16) he
  have e5 := congrArg (fun t => coeff t 11) he
  have e6 := congrArg (fun t => coeff t 6) he
  have e7 := congrArg (fun t => coeff t 1) he
  norm_num [cross_coeff,Finset.sum_range_succ,h.first,h.second,h.left,h.right,
    ha,hb,hc,hp,hq,hr,hs,coeff_C_mul_X_pow] at e1 e2 e3 e4 e5 e6 e7
  have hj : u^12*c*s = J := by linear_combination e7/5
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,hj⟩
  · apply mul_left_cancel₀ (pow_ne_zero 12 h.unit)
    linear_combination e1/5
  · apply mul_left_cancel₀ (pow_ne_zero 12 h.unit)
    linear_combination e2/5
  · apply mul_left_cancel₀ (pow_ne_zero 12 h.unit)
    linear_combination e3/5
  · apply mul_left_cancel₀ (pow_ne_zero 12 h.unit)
    linear_combination e4/5
  · apply mul_left_cancel₀ (pow_ne_zero 12 h.unit)
    linear_combination e5/5
  · apply mul_left_cancel₀ (pow_ne_zero 12 h.unit)
    linear_combination e6/5
  intro hz
  exact h.jn (by rw [← hj,hz,mul_zero,zero_mul])

omit [IsAlgClosed K] in
theorem Shape.read (h : Shape f g u J) :
    ∃ v t : K, v ≠ 0 ∧ Color t ∧ 5^7*v^7*u^5*t = J ∧
      Amplitude (f^4) (X*g^3) v := by
  have hu := h.unit
  let a := f.coeff 10/u^5
  let b := f.coeff 5/u^5
  let c := f.coeff 0/u^5
  let p := g.coeff 16/u^7
  let q := g.coeff 11/u^7
  let r := g.coeff 6/u^7
  let s := g.coeff 1/u^7
  have ha : f.coeff 10 = u^5*a := (mul_div_cancel₀ _ (pow_ne_zero _ hu)).symm
  have hb : f.coeff 5 = u^5*b := (mul_div_cancel₀ _ (pow_ne_zero _ hu)).symm
  have hc : f.coeff 0 = u^5*c := (mul_div_cancel₀ _ (pow_ne_zero _ hu)).symm
  have hp : g.coeff 16 = u^7*p := (mul_div_cancel₀ _ (pow_ne_zero _ hu)).symm
  have hq : g.coeff 11 = u^7*q := (mul_div_cancel₀ _ (pow_ne_zero _ hu)).symm
  have hr : g.coeff 6 = u^7*r := (mul_div_cancel₀ _ (pow_ne_zero _ hu)).symm
  have hs : g.coeff 1 = u^7*s := (mul_div_cancel₀ _ (pow_ne_zero _ hu)).symm
  obtain ⟨ht,hj⟩ := h.angle ha hb hc hp hq hr hs
  have hn := ht.first
  refine ⟨u*a/5,(c/a^3)*(s/a^4),div_ne_zero (mul_ne_zero hu hn) (by norm_num),
    ⟨_,_,_,_,_,_,ht.normalize,rfl⟩,?_,gap_amplitude ?_ ?_ h.fd ht.h1⟩
  · rw [← hj]; field_simp
  · refine ⟨h.fd.le,?_,?_,?_⟩
    · rw [coeff_reflect,revAt_zero,h.left]
    · rw [coeff_reflect,revAt_le (by decide)]; exact ha
    intro k hk hl
    rw [coeff_reflect,revAt_le (by omega)]
    exact h.first _ (by omega) (by omega) (by omega) (by omega)
  · refine ⟨h.gd.le,?_,?_,?_⟩
    · rw [coeff_reflect,revAt_zero,h.right]
    · rw [coeff_reflect,revAt_le (by decide)]; exact hp
    intro k hk hl
    rw [coeff_reflect,revAt_le (by omega)]
    exact h.second _ (by omega) (by omega) (by omega) (by omega) (by omega)

end J2.ThreeEightyNine.Triples
