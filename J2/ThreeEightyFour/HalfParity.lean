module

public import J2.ThreeEightyFour.HalfModel
import J2.TwentyThree.Shape

/-! # Common square-free part of two cubics with the same order parities -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Good

variable {K : Type*} [Field K] [CharP K 19]
    {f g l A B U V T : K[X]} {a b c d u v : K}

variable [IsAlgClosed K]

omit [CharP K 19] [IsAlgClosed K] in
theorem as_linear (hf : f.coeff 0 = 1) (hd : f.natDegree ≤ 1) : f = linear (f.coeff 1) := by
  ext i
  match i with
  | 0 => rw [hf,linear_zero]
  | 1 => simp [linear,coeff_one]
  | i+2 => rw [coeff_eq_zero_of_natDegree_lt (by omega)]
           simp [linear,coeff_one]

omit [CharP K 19] [IsAlgClosed K] in
private theorem take_root (hf : f.coeff 0 = 1) (hd : f.natDegree ≤ 3) (ha : a ≠ 0)
    (hr : 0 < f.rootMultiplicity a) :
    ∃ U : K[X], U.coeff 0 = 1 ∧ U.natDegree ≤ 2 ∧ f = linear (-a⁻¹)*U := by
  obtain ⟨T,hT⟩ := dvd_iff_isRoot.mpr ((rootMultiplicity_pos (ne_zero hf)).mp hr)
  let U := C (-a)*T
  have hu : f = linear (-a⁻¹)*U := by
    rw [linear_at ha,hT]
    unfold U
    rw [mul_assoc,← mul_assoc (C _),← map_mul,neg_mul_neg,inv_mul_cancel₀ ha,map_one,one_mul]
  have hu₀ : U.coeff 0 = 1 := by
    rw [hu,coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,linear_zero,
      one_mul,← coeff_zero_eq_eval_zero] at hf
    exact hf
  refine ⟨U,hu₀,?_,hu⟩
  rw [hu,natDegree_mul (linear_ne _) (ne_zero hu₀),linear_at ha,natDegree_mul
    (X_sub_C_ne_zero _) (C_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero ha))),
    natDegree_X_sub_C,natDegree_C] at hd
  omega

omit [CharP K 19] in
theorem parity (hb : B.coeff 0 = 1) (ht : T.coeff 0 = 1)
    (db : B.natDegree ≤ 3) (dt : T.natDegree ≤ 3)
    (ho : ∀ x, B.rootMultiplicity x % 2 = T.rootMultiplicity x % 2) :
    T = B ∨ ∃ a b c : K, B = linear c*(linear a)^2 ∧ T = linear c*(linear b)^2 := by
  by_cases hh : ∀ x, 2 ∣ B.rootMultiplicity x
  · obtain ⟨U,hu,he⟩ := power_of_orders hb 2 hh
    obtain ⟨V,hv,hf⟩ := power_of_orders ht 2 (fun x => by have := ho x; have := hh x; omega)
    rw [he,natDegree_pow] at db
    rw [hf,natDegree_pow] at dt
    right
    refine ⟨U.coeff 1,V.coeff 1,0,?_,?_⟩
    · rw [he,← as_linear hu (by omega)]; simp [linear]
    rw [hf,← as_linear hv (by omega)]; simp [linear]
  push Not at hh
  obtain ⟨x,hx⟩ := hh
  have hn : x ≠ 0 := by
    have he := (rootMultiplicity_pos (ne_zero hb)).mp (show 0 < B.rootMultiplicity x by omega)
    rintro rfl
    exact one_ne_zero (hb.symm.trans ((coeff_zero_eq_eval_zero B).trans he))
  obtain ⟨D,hd,dd,he⟩ := take_root hb db hn (by omega)
  obtain ⟨E,hE,dE,hf⟩ := take_root ht dt hn (by have := ho x; omega)
  have hp (z : K) : D.rootMultiplicity z % 2 = E.rootMultiplicity z % 2 := by
    have hw := ho z
    rw [he,hf,rootMultiplicity_mul (mul_ne_zero (linear_ne _) (ne_zero hd)),
      rootMultiplicity_mul (mul_ne_zero (linear_ne _) (ne_zero hE))] at hw
    omega
  rcases TwentyThree.quadratics_parity hd hE dd dE hp with h|⟨U,V,hu,hv,hu',hv'⟩
  · exact .inl (by rw [hf,h,← he])
  rw [hu',natDegree_pow] at dd
  rw [hv',natDegree_pow] at dE
  exact .inr ⟨U.coeff 1,V.coeff 1,-x⁻¹,by rw [he,hu',← as_linear hu (by omega)],
    by rw [hf,hv',← as_linear hv (by omega)]⟩

end J2.ThreeEightyFour.Half
