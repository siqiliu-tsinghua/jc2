module

import J2.Degree230

/-! Independent check of the statement in §1.1 with degree bound 230. -/

open MvPolynomial

example {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (P Q : MvPolynomial (Fin 2) K) (c : K) (hc : c ≠ 0)
    (hj : pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q = C c)
    (hd : max P.totalDegree Q.totalDegree ≤ 230) :
    ∃ e : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      e (X 0) = P ∧ e (X 1) = Q :=
  (J2.isAuto_iff_equiv P Q).mp (J2.jc2_le_230 K P Q hd ⟨c,hc,hj⟩)
