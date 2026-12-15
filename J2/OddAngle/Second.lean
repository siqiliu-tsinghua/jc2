module

public import J2.OddAngle.Scalar

/-! # The second residue for masses nine, eleven and thirteen -/

@[expose] public section
noncomputable section
namespace J2.OddAngle
open Polynomial NinetyNine.Eight

variable {K : Type*} [Field K] [CharZero K] {m n k : ℕ}
    {A B S L R T U D Z s v r h b c : K[X]} {a u J t : K}

/-- The two congruences modulo 4aX² + 1 force it to divide 38753. -/
theorem Frame.absurd (g : Frame m s v h Z a) : False := by
  let c := short a v h
  let D := line a
  let H := factor h
  have hm := g.size
  have h₁ : 4*c+13 = -7*D := by
    unfold c D
    rw [g.slope]
    unfold line
    ring
  have h₂ : c^2+9*(D*c)+27*(D^2*(1+C a*X^2)) = 7*H := g.exact_multiple
  let W := -7*(4*c-13)+144*c+432*(D*(1+C a*X^2))
  have hw : 112*H-169 = D*W := by
    unfold W
    linear_combination -16*h₂ + (4*c-13)*h₁
  have h₃ : c-4*H^2 = D*(9*(X^2*v)-9) := by
    unfold c H D short
    ring
  have hd : D ∣ (38753:K[X]) := by
    refine ⟨-784*7-W*(112*H+169)-3136*(9*(X^2*v)-9),?_⟩
    linear_combination 784*h₁ - (112*H+169)*hw - 3136*h₃
  have h₄ : D.natDegree = 0 := Nat.eq_zero_of_le_zero
    ((natDegree_le_of_dvd hd (by norm_num)).trans (by simp))
  have h₅ : D = 1 := by
    rw [eq_C_of_natDegree_eq_zero h₄,coeff_zero_eq_eval_zero]
    simp [D,line]
  have h₆ : a = 0 := by
    have hh : 4*(C a*X^2) = 0 := add_right_cancel (show 4*(C a*X^2)+1 = 0+1 by
      rw [zero_add]; exact h₅)
    simpa using hh
  have hh : 7*factor h = (7:K[X]) := by
    rw [← g.exact_multiple,g.slope,h₆]
    simp only [line,map_zero]
    ring
  have hf : factor h = 1 := mul_left_cancel₀ (by norm_num : (7:K[X]) ≠ 0)
    (hh.trans (mul_one _).symm)
  have he := g.full
  rw [hf,natDegree_one] at he
  omega

/-- The next odd coefficient is nonzero for each of the three masses. -/
theorem second (g : EndForm 2 3 m 2 A B u J) (hn : J ≠ 0)
    (hm : 9 ≤ m) (hm' : m ≤ 13) (ho : m%2 = 1)
    (ht : T.degree < 2*m) (hh : A ∣ B-T)
    (hu : U.degree < 2*m) (hu' : A ∣ X^2*B-U) : U.coeff (2*m-1) ≠ 0 := by
  intro hz
  obtain ⟨_,_,_,_,_,r,h₁,h₂,h₃⟩ := setup g hn hm hm' ho ht hh hu hu' hz
  obtain ⟨_,_,_,_,p⟩ := frame r hm hm' h₁ h₂ h₃
  exact p.absurd

end J2.OddAngle
