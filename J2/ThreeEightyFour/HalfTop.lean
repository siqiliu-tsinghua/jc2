module

public import J2.ThreeEightyFour.HalfRows

/-! # The top two perturbed coefficients of the marked mother -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial GD Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {J z u v : K} {H A B f g s : K[X]} {i j k : ℕ} {a b D E V : K[X]} {w c d r : K}

omit [IsAlgClosed K] in
theorem Rows.top (t : Rows A B a b D E V r w c d) (ha : A.natDegree ≤ 46)
    (hx : a.natDegree ≤ 47) :
    a.coeff 47 = 45*w*A.coeff 46 ∧
    6*D.coeff 48 = (279*w/2)*a.coeff 47+132*V.coeff 3*A.coeff 46 := by
  have da : (derivative A).natDegree ≤ 45 := (natDegree_derivative_le A).trans (by omega)
  have dx : (derivative a).natDegree ≤ 46 := (natDegree_derivative_le a).trans (by omega)
  have dv : (derivative V).natDegree ≤ 2 :=
    (natDegree_derivative_le V).trans (by have := t.degree; omega)
  constructor
  · rw [t.first,add_mul,coeff_sub,coeff_add,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (show (derivative A).natDegree < 47 by omega),
      mul_assoc (C w),coeff_C_mul,show 47 = 45+2 by rfl,coeff_X_pow_mul,
      mul_assoc (C w),coeff_C_mul,coeff_X_mul,coeff_derivative]
    norm_num
    ring
  have hp := congrArg (fun F : K[X] => F.coeff 48) t.small
  simp only [add_mul,mul_assoc,coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul] at hp
  rw [coeff_eq_zero_of_natDegree_lt (show (derivative a).natDegree < 48 by omega),
    show 48 = 46+2 by rfl,coeff_X_pow_mul,coeff_X_mul,
    show 46+2 = 3+45 by rfl,coeff_mul_add_eq_of_natDegree_le t.degree da,
    show 3+45 = 2+46 by rfl,coeff_mul_add_eq_of_natDegree_le dv ha,
    coeff_derivative,coeff_derivative,coeff_derivative] at hp
  norm_num [coeff_C] at hp
  linear_combination hp

omit [CharZero K] [IsAlgClosed K] in
theorem Mark.square (h : Mark H) :
    (H^2).coeff 47 = 2*H.coeff 23*H.coeff 24 ∧
    (H^2).coeff 48 = H.coeff 24^2+2*H.coeff 23*H.coeff 25 := by
  obtain ⟨T,ht,_⟩ := order_factor h.ne 0
  rw [map_zero,sub_zero,h.root] at ht
  rw [ht,mul_pow,← pow_mul,show 47 = 1+23*2 by rfl,show 48 = 2+23*2 by rfl,
    show 24 = 1+23 by rfl,show 25 = 2+23 by rfl]
  rw [coeff_X_pow_mul,coeff_X_pow_mul,coeff_X_pow_mul,coeff_X_pow_mul,coeff_X_pow_mul]
  simp only [pow_two,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => T.coeff j*T.coeff k)]
  norm_num [Finset.sum_range_succ]
  constructor <;> ring

omit [IsAlgClosed K] in
theorem Column.curve (h : Column P Q R H J) (p : Site P Q f g s (H.coeff 23) J)
    (t : Rows (border (expandAt 46 P)) (border (expandAt 69 Q))
      (TwoTwentyEight.line 46 1 P) (TwoTwentyEight.line 69 1 Q)
      (TwoTwentyEight.line 46 2 P) (TwoTwentyEight.line 69 2 Q) V r w c d) :
    Curve H w (V.coeff 3/2) := by
  obtain ⟨h₁,h₂⟩ := t.top p.term.da.le (line_le p.p 1)
  have ht : (border (expandAt 46 P)).coeff 46 = H.coeff 23^2 := p.term.leadA
  obtain ⟨ha,hb⟩ := h.mark.square
  rw [line_entry p.p (i := 1) (j := 47) (k := 0) rfl,← coeffX_coeff,coeffX_zero,h.first,ha,ht] at h₁
  rw [line_entry p.p (i := 2) (j := 48) (k := 0) rfl,← coeffX_coeff,coeffX_zero,h.first,hb,ht,
    line_entry p.p (i := 1) (j := 47) (k := 0) rfl,← coeffX_coeff,coeffX_zero,h.first,ha] at h₂
  have he : 45*H.coeff 23*w = 2*H.coeff 24 := by
    apply mul_left_cancel₀ p.term.unit
    linear_combination -h₁
  refine ⟨he,?_⟩
  apply mul_left_cancel₀ p.term.unit
  linear_combination -h₂/12 + (H.coeff 23*w*6-H.coeff 24/4)*he

theorem Mark.nonzero (h : Mark H) (t : Curve H u v) : u ≠ 0 := by
  obtain ⟨S,hS⟩ := h.clock
  have hv := TwentyThree.mother (c := 3) hS h.root h.light (by rw [h.degree]; decide)
    (by rw [h.degree]; decide)
  rintro rfl
  exact hv (by simpa using t.first.symm)

end J2.ThreeEightyFour.Half
