module

public import J2.TwentyThree.Shape

/-! # The divided coefficient and the first eleven coefficients of the square root -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial GD Good

variable {K : Type*} [Field K] [CharP K 19] {f g l A B T S : K[X]}

omit [CharP K 19] in
theorem Quadratics.linear (q : Quadratics f g l A B) : A.coeff 1 = B.coeff 1 := by
  obtain ⟨d,hd⟩ := q.shift
  rw [hd,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

omit [CharP K 19] in
theorem coeff_pow_one (ha : A.coeff 0 = 1) (n : ℕ) :
    (A^n).coeff 1 = n*A.coeff 1 := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ,at_one,ha,ih,unit_origin_pow ha]
    push_cast; ring

theorem Quadratics.relation (q : Quadratics f g l A B)
    (ht : T.coeff 0 = 1) (he : f = A^7*T) :
    2*(A^11*T^7).coeff 19 = (T.coeff 1)^19 := by
  have hf : (f^7).coeff 19 = (A^11*T^7).coeff 19 + (2*A.coeff 1)^19 := by
    rw [he,show (A^7*T)^7 = (A^11*T^7)*(A^2)^19 by ring,
      times_nineteen _ (unit_origin_pow q.a0 2),unit_origin_mul (unit_origin_pow q.a0 _)
        (unit_origin_pow ht _),one_mul,coeff_pow_one q.a0]
    norm_num
  have hg : f.coeff 1 = 7*A.coeff 1 + T.coeff 1 := by
    rw [he,at_one,unit_origin_pow q.a0,coeff_pow_one q.a0,ht]
    push_cast; ring
  have h := q.first_nineteen
  have hp (n : ℕ) : (↑n*A.coeff 1)^19 = (n:K)*(A.coeff 1)^19 := by
    simpa only [map_natCast,frobenius_def] using map_mul (frobenius K 19) (n:K) (A.coeff 1)
  have h₂ := hp 2
  have h₇ := hp 7
  push_cast at h₂ h₇
  rw [hf,hg,← q.linear,add_pow_char _ _ 19,h₂,h₇] at h
  linear_combination h

theorem power_congr (ha : A.coeff 0 = 1) : Agree 11 (A^19) 1 := by
  have he : X ∣ A-1 := X_dvd_iff.mpr (by rw [coeff_sub,ha,coeff_one_zero,sub_self])
  have ht := pow_dvd_pow_of_dvd he 19
  rw [sub_pow_char,one_pow] at ht
  exact (show Agree 19 _ _ from ht).lower (by decide)

theorem Quadratics.root (q : Quadratics f g l A B)
    (he : f = A^7*T) (hs : S.coeff 0 = 1)
    (hr : Agree 11 (S^2) f) : Agree 11 S (A^13*T^10) := by
  have h : Agree 11 S (f^10) := by
    have h₁ := (Agree.refl f).mul (power_congr q.f0)
    rw [mul_one,show f*f^19 = (f^10)^2 by ring] at h₁
    have h₂ := hr.trans h₁.symm
    rw [Agree,show S^2-(f^10)^2 = (S+f^10)*(S-f^10) by ring] at h₂
    apply (xpow_cancel (f := S+f^10) ?_).mp h₂
    rw [eval_add,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,hs,
      unit_origin_pow q.f0,one_add_one_eq_two]
    exact natCast_nonzero (by decide : 0 < 2) (by decide : 2 < 19)
  apply h.trans
  rw [he,show (A^7*T)^10 = (A^13*T^10)*(A^19)^3 by ring]
  simpa only [one_pow,mul_one] using (Agree.refl (A^13*T^10)).mul ((power_congr q.a0).pow 3)

end J2.TwentyThree
