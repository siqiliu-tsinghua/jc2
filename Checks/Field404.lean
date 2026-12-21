module

import J2
import Mathlib.Data.Fin.VecNotation

/-! Independent tests of descent in degree 404, including both inverse compositions. -/

open MvPolynomial

example {K : Type*} [Field K] [CharZero K]
    (P Q : MvPolynomial (Fin 2) K) (c : K) (hc : c ≠ 0)
    (hj : pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q = C c)
    (hd : max P.totalDegree Q.totalDegree ≤ 404) :
    ∃ U V : MvPolynomial (Fin 2) K,
      aeval ![P, Q] U = X 0 ∧ aeval ![P, Q] V = X 1 ∧
      aeval ![U, V] P = X 0 ∧ aeval ![U, V] Q = X 1 := by
  have pair (A B : MvPolynomial (Fin 2) K) :
      (fun i : Fin 2 => if i = 0 then A else B) = ![A, B] := by
    funext i
    fin_cases i <;> rfl
  simpa only [J2.subst, J2.x, J2.y, pair] using
    (J2.isAuto_iff_inverse P Q).mp (J2.jc2_le_404_field K P Q hd ⟨c, hc, hj⟩)

example (P Q : MvPolynomial (Fin 2) ℂ) (c : ℂ) (hc : c ≠ 0)
    (hj : pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q = C c)
    (hd : max P.totalDegree Q.totalDegree ≤ 404) :
    ∃ e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ,
      e (X 0) = P ∧ e (X 1) = Q :=
  (J2.isAuto_iff_equiv P Q).mp (J2.jc2_le_404_complex P Q hd ⟨c, hc, hj⟩)
