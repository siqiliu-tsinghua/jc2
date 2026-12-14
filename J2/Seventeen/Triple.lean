module

public import J2.Seventeen.Normal

/-! # The triple family in coordinates centered at its triple root -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Good GD

variable {K : Type*} [Field K] [CharP K 7] {f g l A B : Polynomial K}
variable [IsAlgClosed K] {T R : K[X]} {a b : K}

def tripleBase (a b : K) := linear a^7*linear b^3*quad (3*b-a) (3*a^2+5*b^2)

omit [IsAlgClosed K] [CharP K 7] in
theorem first_two {d c : K} (hr : R.coeff 0 = 1)
    (he : linear a^3*linear b = R*linear d^2+C c*X^4) :
    3*a+b = R.coeff 1+2*d ∧ 3*a^2+3*a*b = R.coeff 2+2*R.coeff 1*d+d^2 := by
  have hx := congrArg (fun p : K[X] => p.coeff 1) he
  have hy := congrArg (fun p : K[X] => p.coeff 2) he
  simp only [coeff_add,convolution] at hx hy
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,Nat.reduceAdd]
    at hx hy
  simp only [linear_coeff] at hx hy
  simp only [linear,coeff_add,coeff_one,coeff_C_mul,coeff_X,hr] at hx hy
  norm_num [Nat.choose] at hx hy
  constructor
  · linear_combination hx
  · linear_combination hy

theorem triple_normal (q : Quartics f g l A B) (t : Split A T a) (ha : a ≠ 0) :
    ∃ b, f = tripleBase a b ∧ (b = 0 ∨ b^2 = 5*a^2) := by
  obtain ⟨b,d,R,hd,hr,hr',hs,hl,hb,hf⟩ := triple_case q t ha
  obtain ⟨c,hc⟩ := q.shift
  rw [hl,hb] at hc
  obtain ⟨hx,hy⟩ := first_two hr hc
  have he : R.coeff 1 = 3*b-a := by clear * - hd hx; grind
  have hj : R.coeff 2 = 3*a^2+5*b^2 := by clear * - hd hx hy; grind
  refine ⟨b,?_,?_⟩
  · rw [hf,tripleBase,← he,← hj,← quad_of_degree hr hr']
  rcases hs with h|h
  · exact Or.inl h
  rw [coeff_eq_zero_of_natDegree_lt (show R.natDegree < 2 by omega)] at hj
  right
  clear * - hj
  grind

end J2.Seventeen
