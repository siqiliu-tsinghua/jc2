module

public import J2.FourHundred.FifteenTwoLinear

/-! # Missing low rows at a triple angle -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo.Jet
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

theorem flat (h : Data P Q J) (hb : b ≠ 0) (hp : border P = sm b) (hq : border Q = lg b) :
    coeffX P 1 = 0 ∧ coeffX Q 1 = 0 ∧ coeffX P 2 = 0 ∧ coeffX Q 2 = 0 := by
  have e₁ := bracket_row h (D:=fun _ => False) (i:=1)
    ⟨by decide,fun _ _ _ => by omega⟩ (by simp) (by simp)
  have hu := h.small.row6_1
  have hv := h.large.row15_1
  rw [hp,hq,hu,hv] at e₁
  obtain ⟨a₁,b₁,c₁,d₁⟩ := solve1 hb e₁
  simp only [a₁,b₁,c₁,d₁,term_zero,add_zero] at hu hv
  have e₂ := bracket_row h (D:=fun j => j = 1) (i:=2)
    ⟨by decide,fun _ _ _ => by omega⟩ (by rintro _ _ rfl; exact hu)
      (by rintro _ _ rfl; exact hv)
  have ht := h.small.row6_2
  have hw := h.large.row15_2
  rw [hp,hq,ht,hw] at e₂
  obtain ⟨a₂,b₂,c₂,d₂⟩ := solve2 hb e₂
  simp only [a₂,b₂,c₂,d₂,term_zero,add_zero] at ht hw
  exact ⟨hu,hv,ht,hw⟩

end J2.FourHundred.FifteenTwo.Jet
