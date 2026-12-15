module

public import J2.FivePair.Tail
public import J2.FivePair.Phases

/-! # Reading both resonant convolutions directly from the GD tangent -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD

variable {K : Type*} [Field K] {A B D N U V T R f g s l W : K[X]}
    {a b c d e J u v t k w : K} {m n p q r i : ℕ}


theorem product_coeff (A B : K[X]) (i : ℕ) :
    (A*B).coeff i = ∑ l ∈ Finset.range (i+1), A.coeff l*B.coeff (i-l) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l j => A.coeff l*B.coeff j) i

variable [CharZero K]

namespace Tail

variable (h : Tail f U s V W u J k)
include h

theorem fourth (hn : Normalized f a c d e t) (hl : Jet 1 4 3 f l) :
    (variation 12 2 7 l V).coeff 2 =
      10*(t^2/4)*V.coeff 0+4*k*(phaseOne a c d e*t^9) := by
  rw [← (hn.phases h.series).1]
  obtain ⟨h₁,h₂⟩ := hn.fourth hl
  have h₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hl.value]
  rw [variation,mul_assoc _ l V,coeff_sub,coeff_sub,coeff_natCast_mul,coeff_natCast_mul,
    ← Nat.cast_mul,coeff_natCast_mul]
  norm_num [product_coeff,Finset.sum_range_succ,radial_coeff,h.cut,h₀,h₁,h₂]
  ring

theorem half (hn : Normalized f a c d e t) (hl : Jet 2 4 4 f l) :
    (variation 6 2 7 l V).coeff 3 =
      4*(c*t^3/2)*V.coeff 0+2*k*(phaseTwo a c d e*t^10) := by
  rw [← (hn.phases h.series).2]
  obtain ⟨h₁,h₂,h₃⟩ := hn.half hl
  have h₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hl.value]
  rw [variation,mul_assoc _ l V,coeff_sub,coeff_sub,coeff_natCast_mul,coeff_natCast_mul,
    ← Nat.cast_mul,coeff_natCast_mul]
  norm_num [product_coeff,Finset.sum_range_succ,radial_coeff,h.cut,h₀,h₁,h₂,h₃]
  ring

theorem first_weight (hg : Jet 5 4 11 f g) (hl : Jet 1 4 3 f l) :
    Agree 3 (g*W) (f^2*variation 12 2 7 l V) := by
  have hf : Agree 3 g (f*l) := by
    simpa only [pow_one] using (hg.lower (by decide : 3 ≤ 11)).quotient hl
      (by decide : 5*1 = 4*1+1)
  have he := hl.weighted_tail (by decide) (j := 12) (by decide) (h.difference.lower (by decide))
  rw [sq,mul_assoc]
  refine ((hf.mul (Agree.refl _)).trans ?_)
  rw [mul_assoc]
  exact (Agree.refl _).mul he

theorem second_weight (hg : Jet 5 4 11 f g) (hl : Jet 2 4 4 f l) :
    Agree 4 (f*g^2*W) (f^4*variation 6 2 7 l V) := by
  have hf := (hg.lower (by decide : 4 ≤ 11)).quotient hl (by decide : 5*2 = 4*2+2)
  have he := hl.weighted_tail (by decide) (j := 6) (by decide) h.difference
  refine (((Agree.refl f).mul hf).mul (Agree.refl W)).trans ?_
  convert (Agree.refl (f^3)).mul he using 1 <;> ring

end Tail

end J2.FivePair
