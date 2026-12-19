module

public import J2.ThreeEightyFour.HalfCube

/-! # The generic seventh power and the loss of two coefficients at infinity -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Good

variable {K : Type*} [Field K] [CharP K 19]
    {f g l A B U V T : K[X]} {a b c d u v : K}

omit [CharP K 19] in
theorem form3 (h : B.coeff 0 = 1) (hd : B.natDegree ≤ 3) :
    B = top (B.coeff 1) (B.coeff 2) (B.coeff 3) := by
  ext i
  obtain ⟨h₀,h₁,h₂,h₃⟩ := coeffs (B.coeff 1) (B.coeff 2) (B.coeff 3)
  match i with
  | 0 => exact h.trans h₀.symm
  | 1 => exact h₁.symm
  | 2 => exact h₂.symm
  | 3 => exact h₃.symm
  | i+4 =>
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [top,quad,linear,coeff_one]

theorem char_poly : (19 : K[X]) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (K[X]) 19

theorem slope_top (a b d : K) : slope (top a b d) = 3*quad (7*a) (13*b) := by
  rw [slope_same (A := top a b d) (B := quad a b) (d := d) rfl]
  simp only [slope,quad,linear,derivative_add,derivative_mul,derivative_X_pow,
    derivative_X,derivative_C,derivative_one,C_eq_natCast,map_mul,map_ofNat]
  norm_num
  linear_combination -(C a*X+2*C b*X^2)*(char_poly (K := K))

omit [CharP K 19] in
theorem quad_zero (a b : K) : (quad a b).coeff 0 = 1 := by
  simp [quad,linear]

variable [IsAlgClosed K]

theorem Cubics.ordinary (q : Cubics f g l A B) (hf : f = A^7*B)
    (hd : 2*A.natDegree+3*B.natDegree ≤ 12) (bad : Bad (A^13*B^10)) : False := by
  have hB := form3 q.b0 q.bounds.2
  have hs : slope B = 3*quad (7*B.coeff 1) (13*B.coeff 2) := by
    exact (congrArg slope hB).trans (slope_top _ _ _)
  have he := short_seventh (E := B) (U := 1) (V := 1) (J := quad (7*B.coeff 1) (13*B.coeff 2))
    q hf q.b0 (by simp) (by simp) (by rw [mul_one,hs]) (by rw [one_mul,quad_zero])
  rw [one_mul] at he
  obtain ⟨d,hA⟩ := q.shift
  by_cases ht : B.natDegree ≤ 2
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < 3),top,map_zero,zero_mul,
      add_zero] at hB
    have ha : A = top (B.coeff 1) (B.coeff 2) d := by
      exact hA.trans (congrArg (· + C d*X^3) hB)
    obtain ⟨h₁,h₂,h₃⟩ := test0 ha hB he bad
    rw [h₁,h₂,h₃] at ha
    rw [h₁,h₂] at hB
    apply q.live
    rw [hf,ha,hB]
    simp [top,quad,linear]
  have hlin := as_linear q.a0 (by omega)
  have hh : B = linear (A.coeff 1)+C (-d)*X^3 := by
    rw [map_neg]
    linear_combination hlin - hA
  have ho (a d : K) : (linear a+C d*X^3).coeff 1 = a ∧
      (linear a+C d*X^3).coeff 2 = 0 := by
    simp [linear,coeff_one,coeff_X_pow]
  rw [hh,(ho _ _).1,(ho _ _).2,mul_zero,← hh] at he
  obtain ⟨h₁,h₂⟩ := test3 hlin hh he bad
  rw [h₁] at hlin
  rw [h₁,h₂] at hh
  apply q.live
  rw [hf,hlin,hh]
  simp [linear]

end J2.ThreeEightyFour.Half
