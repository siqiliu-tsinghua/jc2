module

public import J2.FivePairs.Reverse

/-! # All five shapes of the quadratic in a single normalization -/

@[expose] public section
noncomputable section
namespace J2.FivePairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g l p q : K[X]} {F G L R : Polynomial (ResidueField A)} {a b c d t u v z r : K}
  {i j k m n : ℕ}

theorem Test.monic_quad [CharP K 17] [IsAlgClosed K] (h : Test f g p r) :
    ∃ F G D : K[X], Test F G D r ∧ G.coeff 2 = 1 := by
  have hn : g.coeff 2 ≠ 0 := by
    rw [← h.degrees.2,coeff_natDegree,leadingCoeff_ne_zero]
    exact Good.ne_zero h.g0
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (g.coeff 2)⁻¹ (by decide : 0 < 2)
  have hd' : d ≠ 0 := by rintro rfl; simp at hd; exact hn hd.symm
  refine ⟨Good.dilate d f,Good.dilate d g,Good.dilate d p,
    ⟨⟨by simp [coeff_dilate,h.f0],by simp [coeff_dilate,h.g0],
      by rw [SevenPairs.deg_scale hd']; exact h.fp,
      (dilate_degree ..).trans h.df,(dilate_degree ..).trans h.dg,?_⟩,
      by simp [coeff_dilate,h.p0],(dilate_degree ..).trans h.dp,h.angle,?_⟩,
    by rw [coeff_dilate,hd,mul_inv_cancel₀ hn]⟩
  · have ht := congrArg (Good.dilate d) h.source
    rw [← bracket_eq,bracket_dilate,bracket_eq]
    simpa only [map_add,map_mul,map_ofNat] using ht
  simpa only [map_add,map_mul,map_pow,dilate_C] using map_dvd (Good.dilate d) h.cube

structure Shape (f : K[X]) (u : K) : Prop where
  c1 : f.coeff 1 = 15*u
  c2 : f.coeff 2 = 7*u^2+11
  c3 : f.coeff 3 = 11*u^3+9*u
  c4 : f.coeff 4 = 7*u^4+8
  eq : 3*u^5+16*u^3+11*u = 0

theorem Small.shape [CharP K 17] (h : Small f g) (hn : g.coeff 2 = 1) :
    Shape f (g.coeff 1) := by
  let u := g.coeff 1
  have row (i : ℕ) := congrArg (fun F : K[X] => F.coeff i) h.source
  have e₁ := row 1
  have e₂ := row 2
  have e₃ := row 3
  have e₄ := row 4
  have e₅ := row 5
  have hG (i : ℕ) (hi : 2 < i) := coeff_eq_zero_of_natDegree_lt (h.dg.trans_lt hi)
  have hF := coeff_eq_zero_of_natDegree_lt (h.df.trans_lt (by decide : 4 < 5))
  simp only [coeff_add,theta_coeff,coeff_ofNat_mul,coeff_product,Finset.sum_range_succ,
    radial_coeff] at e₁ e₂ e₃ e₄ e₅
  norm_num [h.f0,h.g0,hn,hF,show (9:K[X]) = C 9 by rw [map_ofNat]] at e₁ e₂ e₃ e₄ e₅
  simp (disch := decide) only [hG,mul_zero,add_zero,zero_add] at e₃ e₄ e₅
  have hp : (17:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 17
  have h₁ : f.coeff 1 = 15*u := by
    apply mul_left_cancel₀ (show (12:K) ≠ 0 by
      exact_mod_cast natCast_nonzero (p := 17) (K := K) (by decide : 0 < 12) (by decide))
    linear_combination e₁-11*u*hp
  rw [h₁] at e₂ e₃
  have h₂ : f.coeff 2 = 7*u^2+11 := by
    apply mul_left_cancel₀ (show (15:K) ≠ 0 by
      exact_mod_cast natCast_nonzero (p := 17) (K := K) (by decide : 0 < 15) (by decide))
    linear_combination e₂-(15*u^2+10)*hp
  rw [h₂] at e₃ e₄
  have h₃ : f.coeff 3 = 11*u^3+9*u := by
    linear_combination e₃-(f.coeff 3+6*u^3+16*u)*hp
  rw [h₃] at e₄ e₅
  have h₄ : f.coeff 4 = 7*u^4+8 := by
    apply mul_left_cancel₀ (show (4:K) ≠ 0 by
      exact_mod_cast natCast_nonzero (p := 17) (K := K) (by decide : 0 < 4) (by decide))
    linear_combination e₄-(f.coeff 4+12*u^4+13*u^2+9)*hp
  rw [h₄] at e₅
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  linear_combination -e₅+(8*u^5+10*u^3+17*u)*hp

end J2.FivePairs
