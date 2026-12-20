module

public import J2.FourHundred.FifteenThreeOuterLeading

/-! # Missing low rows at a double angle -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree.Outer
open Polynomial Residue TwoForty.First

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e f k u v J : K}
  {A B G H : K[X]} {m i j n : ℕ}

theorem bracket_row {D : ℕ → Prop} (h : Data P Q J) (hi : SeparatedRow D i)
    (hp : ∀ j < i, D j → coeffX P j = 0) (hq : ∀ j < i, D j → coeffX Q j = 0) :
    lin i (border P) (border Q) (coeffX P i) (coeffX Q i) = 0 := by
  have e := congrArg (fun T => coeffX T i) h.bracket
  change coeffX _ _ = coeffX _ _ at e
  rw [← vertical_C,← one_mul (vertical (C J)),← pow_zero (x K),coeffX_x_vertical,
    ite_eq_right hi.1.ne',localJac,coeffX_sub] at e
  have hs (Z : Plane K) (u : ∀ j < i, D j → coeffX Z j = 0) (m : ℤ) :
      ∀ j < i, D j → coeffX (radial m Z) j = 0 :=
    fun j hj a => by rw [coeffX_radial,u j hj a,mul_zero]
  have ht (Z : Plane K) (u : ∀ j < i, D j → coeffX Z j = 0) :
      ∀ j < i, D j → coeffX (MvPolynomial.pderiv 1 Z) j = 0 :=
    fun j hj a => by rw [coeffX_dy,u j hj a,map_zero]
  rw [hi.product (hs P hp _) (ht Q hq),hi.product (ht P hp) (hs Q hq _)] at e
  have hr (Z : Plane K) (m : ℤ) : border (radial m Z) = m*border Z := by
    rw [← coeffX_zero,coeffX_radial,coeffX_zero,Nat.cast_zero,sub_zero]
  rw [hr,hr,border_dy,border_dy,coeffX_radial,coeffX_radial,coeffX_dy,coeffX_dy] at e
  simp only [lin,map_sub,map_natCast,map_ofNat]
  push_cast at e
  linear_combination e

variable [CharZero K]

theorem solve1 (hb : b ≠ 0)
    (h : lin 1 (sm b) (lg b) (term 2 a) (term 6 c+term 1 d) = 0) :
    a = 0 ∧ c = 0 ∧ d = 0 := by
  have h0 := congrArg (fun A : K[X] => A.coeff 11) h
  have h1 := congrArg (fun A : K[X] => A.coeff 6) h
  have h2 := congrArg (fun A : K[X] => A.coeff 1) h
  norm_num [lin,sm,lg,derivative_add,term_deriv,mul_add,add_mul,term_mul,term_scale,
    coeff_sub,coeff_add,term_coeff] at h0 h1 h2
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination b^2/250*h0 + 3*b/1000*h1 - 9/200*h2
  · apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination -2*b^2/75*h0 + b/200*h1 - 3/40*h2
  · apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination -b^3/75*h0 - b^2/100*h1 - b/20*h2

theorem solve2 (hb : b ≠ 0)
    (h : lin 2 (sm b) (lg b) (term 3 a) (term 7 c+term 2 d) = 0) :
    a = 0 ∧ c = 0 ∧ d = 0 := by
  have h0 := congrArg (fun A : K[X] => A.coeff 12) h
  have h1 := congrArg (fun A : K[X] => A.coeff 7) h
  have h2 := congrArg (fun A : K[X] => A.coeff 2) h
  norm_num [lin,sm,lg,derivative_add,term_deriv,mul_add,add_mul,term_mul,term_scale,
    coeff_sub,coeff_add,term_coeff] at h0 h1 h2
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination -b^2/70*h0 - 3*b/700*h1 - 9/175*h2
  · apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination -19*b^2/210*h0 - b/140*h1 - 3/35*h2
  · apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination -b^3/14*h0 - 3*b^2/140*h1 - 2*b/35*h2

theorem solve7 (hb : b ≠ 0)
    (h : lin 7 (sm b) (lg b) (term 3 a) (term 7 c+term 2 d) = 0) :
    a = 0 ∧ c = 0 ∧ d = 0 := by
  have h0 := congrArg (fun A : K[X] => A.coeff 12) h
  have h1 := congrArg (fun A : K[X] => A.coeff 7) h
  have h2 := congrArg (fun A : K[X] => A.coeff 2) h
  norm_num [lin,sm,lg,derivative_add,term_deriv,mul_add,add_mul,term_mul,term_scale,
    coeff_sub,coeff_add,term_coeff] at h0 h1 h2
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination 11*b^2/125*h0 - 3*b/125*h1 - 9/125*h2
  · apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination 16*b^2/75*h0 - b/25*h1 - 3/25*h2
  · apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination 11*b^3/50*h0 - 3*b^2/50*h1 - 2*b/25*h2

theorem flat (h : Data P Q J) (hb : b ≠ 0) (hp : border P = sm b) (hq : border Q = lg b) :
    coeffX P 1 = 0 ∧ coeffX Q 1 = 0 ∧ coeffX P 2 = 0 ∧ coeffX Q 2 = 0 := by
  have e₁ := bracket_row h (D:=fun _ => False) (i:=1)
    ⟨by decide,fun _ _ _ => by omega⟩ (by simp) (by simp)
  have hu := h.small.row6_1
  have hv := h.large.row10_1
  rw [hp,hq,hu,hv] at e₁
  obtain ⟨a₁,b₁,c₁⟩ := solve1 hb e₁
  simp only [a₁,b₁,c₁,term_zero,add_zero] at hu hv
  have e₂ := bracket_row h (D:=fun j => j = 1) (i:=2)
    ⟨by decide,fun _ _ _ => by omega⟩ (by rintro _ _ rfl; exact hu)
      (by rintro _ _ rfl; exact hv)
  have ht := h.small.row6_2
  have hw := h.large.row10_2
  rw [hp,hq,ht,hw] at e₂
  obtain ⟨a₂,b₂,c₂⟩ := solve2 hb e₂
  simp only [a₂,b₂,c₂,term_zero,add_zero] at ht hw
  exact ⟨hu,hv,ht,hw⟩

end J2.FourHundred.FifteenThree.Outer
