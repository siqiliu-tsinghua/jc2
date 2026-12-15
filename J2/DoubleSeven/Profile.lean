module

public import J2.DoubleSeven.Clearing
public import J2.Moment.ProperDegree

/-! # Proper numerators and the ordinary residue of a double sevenfold column -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ} {ε : K}

open TwoTwentyEight

/-- The proper numerator at x^i is divisible by the indicated power of y(y−1). -/
abbrev Profile (Z : Plane K) (i l : ℕ) (A : K[X]) :=
  Moment.Proper (span K^7) (span K^l*A) Z i 13

theorem Clearing.profile (c : Clearing P Q Z) (h : Twin P Q R f J) (hi : i < 8)
    (hl : 2*i+l ≤ 14) (hl' : l ≤ 7) :
    ∃ A, Profile Z i l A ∧ (span K^l*A).coeff 13 = entry R i 39 := by
  obtain ⟨W,hw,he⟩ := Moment.proper_exists (D := span K^7) (k := 13)
    h.table (by decide) den_monic h.quiet c.relation hi
  have hp : span K^l ∣ coeffX Z i := ends_dvd (k := 14) (fun _ _ e => c.low h e) hl
  have ha : span K^l ∣ W := (dvd_sub_right hp).mp ((pow_dvd_pow _ hl').trans hw.rem)
  obtain ⟨A,rfl⟩ := ha
  exact ⟨_,hw,he⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Profile.value (a : Profile Z i l p) (hl : l < 7) (e : EndPoint z ε) :
    entry (center z Z) i l = ε^l*p.eval z := by
  obtain ⟨W,hW⟩ := a.rem
  have hh : coeffX Z i = span K^l*(p+span K^(7-l)*W) := by
    rw [mul_add,← mul_assoc,← pow_add,Nat.add_sub_of_le hl.le,← hW,add_sub_cancel]
  rw [e.value hh,eval_add,eval_mul,eval_pow]
  have he : (span K).eval z = 0 := by rcases e with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [span]
  rw [he,zero_pow (by omega : 7-l ≠ 0),zero_mul,add_zero]

omit [CharZero K] [IsAlgClosed K] in
theorem Profile.degree_le (h : (span K^l*p).natDegree+j ≤ 2*l+d) :
    p.natDegree+j ≤ d ∨ p = 0 := by
  by_cases he : p = 0
  · exact Or.inr he
  rw [natDegree_mul (span_monic.pow _).ne_zero he,natDegree_pow,span_degree] at h
  left; omega

omit [CharZero K] [IsAlgClosed K] in
theorem slope (hd : (span K^6*f).natDegree ≤ 13) :
    (span K^6*f).coeff 13 = f.eval 1 - f.eval 0 := by
  have hh : (span K^6).natDegree = 12 := by rw [natDegree_pow,span_degree]
  have hf : f.natDegree ≤ 1 := by
    by_cases he : f = 0
    · simp [he]
    rw [natDegree_mul (span_monic.pow 6).ne_zero he,hh] at hd
    omega
  have he : f = C (f.coeff 0)+C (f.coeff 1)*X := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (show f.natDegree < 2 by omega)]
    simp [Finset.sum_range_succ]
  have hx := (span_monic (K:=K) |>.pow 6).coeff_natDegree
  rw [hh] at hx
  have hn := coeff_eq_zero_of_natDegree_lt (show (span K^6).natDegree < 13 by omega)
  conv_lhs => rw [he]
  rw [mul_add,← mul_assoc,coeff_add,coeff_mul_C,hn,coeff_mul_X,coeff_mul_C,hx]
  conv => rhs; rw [he]
  simp

theorem Clearing.pole (c : Clearing P Q Z) (h : Twin P Q R f J) :
    entry R 4 39 = entry (center 1 Z) 4 6-entry (center 0 Z) 4 6 := by
  obtain ⟨A,ha,he⟩ := c.profile h (i := 4) (l := 6) (by decide) (by decide) (by decide)
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  rw [← he,slope ha.degree,Profile.value ha (by decide) e₀,Profile.value ha (by decide) e₁,
    e₀.six,one_pow,one_mul,one_mul]

end J2.DoubleSeven
