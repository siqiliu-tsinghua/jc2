module

public import J2.Orbit363.Bands

/-! # Triangular coefficient equations above degree four -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial

variable {K : Type*} [Field K] {A B Z Y D S H T U V W F G R : K[X]}
    {J u v ν r ω θ a b c d e m n h k t l w : K}


namespace Bands
variable [CharZero K] (p : Bands S F G H D r J h k)
include p


omit [CharZero K] in
theorem upper_at (i : ℕ) :
    3*((S*G).coeff i-(F*F).coeff i)+r*H.coeff i = 0 := by
  have he := congrArg (fun P : K[X] => P.coeff i) p.upper
  simpa only [coeff_add,coeff_ofNat_mul,coeff_sub,coeff_C_mul,coeff_zero] using he

omit [CharZero K] in
theorem lower_at (i : ℕ) :
    (F*G).coeff i-(S*H).coeff i = D.coeff i := by
  rw [← coeff_sub,p.lower]

set_option maxHeartbeats 1300000 in
theorem leading :
    G.coeff 3 = 1 ∧ G.coeff 2 = S.coeff 4 ∧ G.coeff 1 = S.coeff 3+2*h ∧
    G.coeff 0 = S.coeff 2+2*S.coeff 4*h+2*k ∧
    H.coeff 2 = 1 ∧ H.coeff 1 = S.coeff 4 ∧ H.coeff 0 = S.coeff 3+3*h := by
  have cs (i : ℕ) (hi : 5 < i) := coeff_eq_zero_of_natDegree_lt (p.ds.trans_lt hi)
  have cf (i : ℕ) (hi : 4 < i) := coeff_eq_zero_of_natDegree_lt (p.df.trans_lt hi)
  have cg (i : ℕ) (hi : 3 < i) := coeff_eq_zero_of_natDegree_lt (p.dg.trans_lt hi)
  have ch (i : ℕ) (hi : 2 < i) := coeff_eq_zero_of_natDegree_lt (p.dh.trans_lt hi)
  have cd (i : ℕ) (hi : 1 < i) := coeff_eq_zero_of_natDegree_lt (p.dd.trans_lt hi)
  have u₈ := p.upper_at 8
  have u₇ := p.upper_at 7
  have u₆ := p.upper_at 6
  have u₅ := p.upper_at 5
  have l₇ := p.lower_at 7
  have l₆ := p.lower_at 6
  have l₅ := p.lower_at 5
  norm_num [coeff_product,Finset.sum_range_succ,cs,cf,cg,ch,cd,p.cs,p.cf,p.first,p.second,
    p.third] at u₈ u₇ u₆ u₅ l₇ l₆ l₅
  have g₃ : G.coeff 3 = 1 := by linear_combination u₈
  rw [g₃] at u₇ u₆ u₅ l₇ l₆ l₅
  have g₂ : G.coeff 2 = S.coeff 4 := by linear_combination u₇
  rw [g₂] at u₆ u₅ l₆ l₅
  have g₁ : G.coeff 1 = S.coeff 3+2*h := by linear_combination u₆
  rw [g₁] at u₅ l₅
  have g₀ : G.coeff 0 = S.coeff 2+2*S.coeff 4*h+2*k := by linear_combination u₅
  have h₂ : H.coeff 2 = 1 := by linear_combination -l₇
  rw [h₂] at l₆ l₅
  have h₁ : H.coeff 1 = S.coeff 4 := by linear_combination -l₆
  rw [h₁] at l₅
  exact ⟨g₃,g₂,g₁,g₀,h₂,h₁,by linear_combination -l₅⟩

end Bands

end J2.Orbit363
