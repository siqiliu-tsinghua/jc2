module

public import Mathlib.Tactic.ComputeDegree
public import J2.TwoTwentyEight.Stretched

/-! # Transport of the first variation across the cleared quotient -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Residue

variable {K : Type*} [Field K] {P Q Z : Plane K} {J m u v w c : K}
    {d i j k : ℕ} {A B a b H F G : Polynomial K} {ε z : K}

def shift (F : Polynomial K) := GD.radial F-7*F

theorem shift_coeff (F : Polynomial K) (i : ℕ) :
    (shift F).coeff i = (i-7)*F.coeff i := by
  rw [shift,coeff_sub,GD.radial_coeff,coeff_ofNat_mul,sub_mul]

theorem shift_le (F : Polynomial K) : (shift F).natDegree ≤ F.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [shift_coeff,coeff_eq_zero_of_natDegree_lt hi,mul_zero]

/-- Multiplying the differentiated quotient identity by X clears
the logarithmic derivative of the factor X⁷. The whole error is constant. -/
theorem Move.transport (h : Move A B a b u w c) (ha : A.natDegree = 14)
    (h₀ : (A*F-X^7*B).natDegree ≤ 12)
    (h₁ : (A*G+a*F-(X^7*b+7*C ε*X^8*B)).natDegree ≤ 13) :
    (2*X*G-2*(C u+C w*X^2)*shift F+(C w-14*C ε)*X^2*F+C c*X^8).natDegree ≤ 0 := by
  let R := A*F-X^7*B
  let T := A*G+a*F-(X^7*b+7*C ε*X^8*B)
  let L := 2*X*G-2*(C u+C w*X^2)*shift F+(C w-14*C ε)*X^2*F+C c*X^8
  have he : A*L = 2*X*T-2*(C u+C w*X^2)*shift R+(3*C w-14*C ε)*X^2*R := by
    unfold L R T shift GD.radial
    rw [map_sub,derivative_mul,derivative_mul,derivative_pow,derivative_X]
    norm_num [map_ofNat]
    linear_combination -2*X*F*h.first + X^8*h.second
  have hd : (A*L).natDegree ≤ 14 := by
    have hr : R.natDegree ≤ 12 := h₀
    have hs := (shift_le R).trans hr
    have ht : T.natDegree ≤ 13 := h₁
    rw [he]
    compute_degree; omega
  change L.natDegree ≤ 0
  by_cases he : L = 0
  · simp [he]
  rw [natDegree_mul (ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)) he] at hd
  omega

theorem Move.fifth [CharZero K] (h : Move A B a b u w c) (ha : A.natDegree = 14)
    (h₀ : (A*F-X^7*B).natDegree ≤ 12)
    (h₁ : (A*G+a*F-(X^7*b+7*C ε*X^8*B)).natDegree ≤ 13) :
    2*G.coeff 5 = (14*ε-7*w)*F.coeff 4-2*u*F.coeff 6 := by
  have he := coeff_eq_zero_of_natDegree_lt
    ((h.transport ha h₀ h₁).trans_lt (by decide : 0 < 6))
  simp only [mul_assoc,add_mul,sub_mul,coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,
    coeff_X_pow_mul',coeff_X_mul,coeff_X_pow,shift_coeff] at he
  norm_num [shift_coeff] at he
  linear_combination he

theorem Cleared.fifth [CharZero K] (r : Cleared P Q Z) (e : EndPoint z ε)
    (t : Site (center z P) (center z Q) (MvPolynomial.C ε*center z Z) m J)
    (h : Move (line 14 0 (center z P)) (line 21 0 (center z Q))
      (line 14 1 (center z P)) (line 21 1 (center z Q)) u w c) :
    2*entry (center z Z) 5 5 = (14*ε-7*w)*entry (center z Z) 5 4-
      2*u*entry (center z Z) 4 6 := by
  have hd := r.shift z
  rw [map_mul] at hd
  obtain ⟨h₀,h₁⟩ := t.high (e.weight.C_mul ε) e.lines.1 e.lines.2 (by
    rw [mul_assoc,mul_left_comm (center z P),← mul_sub]
    exact dvd_mul_of_dvd_right hd _)
  have he := h.fifth t.degree h₀ h₁
  rw [line_entry (d := 14) t.z (i := 1) (j := 5) (k := 5) rfl,
    line_entry (d := 14) t.z (i := 0) (j := 4) (k := 5) rfl,
    line_entry (d := 14) t.z (i := 0) (j := 6) (k := 4) rfl,entry_scale,entry_scale,entry_scale] at he
  apply mul_left_cancel₀ (show ε ≠ 0 by intro hz; have := e.sq; simp [hz] at this)
  linear_combination he

end J2.TwoTwentyEight
