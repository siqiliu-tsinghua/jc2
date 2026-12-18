module

public import J2.Orbit363.Leading

/-! # The constant terms and the equation separating the two cases -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial

variable {K : Type*} [Field K] {A B Z Y D S H T U V W F G R : K[X]}
    {J u v ν r ω θ a b c d e m n h k t l w : K}


namespace Bands
variable [CharZero K] (p : Bands S F G H D r J h k)
include p


set_option maxHeartbeats 750000 in
theorem central :
    S.coeff 2 = -3*(S.coeff 4*h+k) ∧ S.coeff 1 = 3*h^2 ∧
    S.coeff 0 = 2*h*(S.coeff 4*h+2*k) ∧ F.coeff 0 = h^2 ∧
    h*(S.coeff 4*h+2*k) = 0 := by
  obtain ⟨g₃,g₂,g₁,g₀,h₂,h₁,h₀⟩ := p.leading
  have cg (i : ℕ) (hi : 3 < i) := coeff_eq_zero_of_natDegree_lt (p.dg.trans_lt hi)
  have ch (i : ℕ) (hi : 2 < i) := coeff_eq_zero_of_natDegree_lt (p.dh.trans_lt hi)
  have cd (i : ℕ) (hi : 1 < i) := coeff_eq_zero_of_natDegree_lt (p.dd.trans_lt hi)
  have u₄ := p.upper_at 4
  have u₃ := p.upper_at 3
  have l₄ := p.lower_at 4
  have l₃ := p.lower_at 3
  have l₂ := p.lower_at 2
  norm_num [coeff_product,Finset.sum_range_succ,cg,ch,cd,p.cf,p.first,p.second,p.third,
    g₃,g₂,g₁,g₀,h₂,h₁,h₀] at u₄ u₃ l₄ l₃ l₂
  have cs : S.coeff 2 = -3*(S.coeff 4*h+k) := by linear_combination l₄
  rw [cs] at u₄ u₃ l₃ l₂
  have tx : F.coeff 0 = S.coeff 1-2*h^2 := by linear_combination l₃
  rw [tx] at u₄
  have ds : S.coeff 1 = 3*h^2 := by linear_combination -u₄
  have tf : F.coeff 0 = h^2 := by rw [tx,ds]; ring
  rw [ds,tf] at u₃ l₂
  have es : S.coeff 0 = 2*h*(S.coeff 4*h+2*k) := by linear_combination -l₂
  rw [es] at u₃
  exact ⟨cs,ds,es,tf,by linear_combination u₃⟩

end Bands

end J2.Orbit363
