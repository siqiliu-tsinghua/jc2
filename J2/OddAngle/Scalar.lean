module

public import J2.OddAngle.Eliminate

/-! # The constant and quadratic coefficients of the short relation -/

@[expose] public section
noncomputable section
namespace J2.OddAngle
open Polynomial NinetyNine.Eight

variable {K : Type*} [Field K] [CharZero K] {m n k : ℕ}
    {A B S L R T U D Z s v r h b c : K[X]} {a u J t : K}

namespace Frame

variable (g : Frame m s v h Z a)
include g

theorem exact_multiple :
    (short a v h)^2+9*(line a*short a v h)+27*((line a)^2*(1+C a*X^2)) =
      7*factor h := by
  have hm := g.size
  have hs := g.two
  have ht : Cap ((short a v h)^2+9*(line a*short a v h)+27*((line a)^2*(1+C a*X^2)))
      (m-7) := by
    have h₁ := (hs.pow 2).add (((line_cap a).mul hs).scale 9)
    rcases g.sizes.1 with ⟨rfl,rfl⟩ | ⟨rfl,_⟩
    · have he : Cap (line (0:K)) 0 := by simp [Cap,line]
      have hf : Cap (1+C (0:K)*X^2) 0 := by simp [Cap]
      exact h₁.add (((he.pow 2).mul hf).scale 27)
    have hf : Cap (1+C a*X^2) 2 := by simpa [add_comm] using
      (((show Cap (C a) 0 by simp [Cap]).mul
        (show Cap (X^2:K[X]) 2 from (natDegree_X_pow 2).le)).add (show Cap (1:K[X]) 0 by simp [Cap]))
    exact h₁.add ((((line_cap a).pow 2).mul hf).scale 27)
  obtain ⟨p,hp⟩ := g.multiple
  rw [hp] at ht
  have hc := eq_C_of_natDegree_eq_zero
    (Nat.eq_zero_of_le_zero ((ht.factor g.full (by omega)).trans (by omega)))
  rw [hp,hc,coeff_zero_eq_eval_zero]
  have he := congrArg (fun t : K[X] => t.eval 0) hp
  simp [short,line,factor] at he
  rw [show p.eval 0 = 7 by linear_combination -he,map_ofNat,mul_comm]

theorem shape : ∃ t : K, short a v h = C t*X^2-5 ∧
    t = 9*v.eval 0+8*h.eval 0-36*a := by
  let T := 9*(line a*v)+8*h+4*(X^2*h^2)-36*C a
  have he : short a v h+5 = X^2*T := by
    unfold short T factor line
    ring
  have hd : Cap (X^2*T) 2 := by
    rw [← he]
    exact g.two.add (show Cap (5:K[X]) 0 by simp [Cap])
  have ht := eq_C_of_natDegree_eq_zero
    (Nat.eq_zero_of_le_zero (hd.factor (natDegree_X_pow 2) (by decide)))
  refine ⟨T.eval 0,?_,?_⟩
  · rw [ht,coeff_zero_eq_eval_zero] at he
    linear_combination he
  simp [T,line]

theorem slope : short a v h = -(7*(C a*X^2))-5 := by
  obtain ⟨t,ht,hv⟩ := g.shape
  have ha := g.exact_multiple
  rw [ht] at ha
  unfold line factor at ha
  have h₁ : (C t)^2*X^2 + 36*C a*C t*X^2 + 432*(C a)^3*X^4 +
      648*(C a)^2*X^2 + 63*C a-C t = 7*h := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := K)))
    linear_combination ha
  have h₂ := congrArg (fun p : K[X] => p.eval 0) h₁
  have h₃ := congrArg (fun p : K[X] => p.eval 0) g.relation
  simp at h₂ h₃
  have h₄ : t = -7*a := by
    linear_combination (7*hv - 2*h₂ - 21*g.zero + 63*h₃)/9
  rw [ht,h₄,map_mul,map_neg,map_ofNat]
  ring

end Frame

end J2.OddAngle
