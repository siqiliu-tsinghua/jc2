module

public import J2.Integral364.Resize

/-! # Lifting a root and reading the first nonzero translated row -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial
open scoped Classical

open Good IsLocalRing
variable {K : Type*} [Field K] {R : ValuationSubring K} {A B E T W : K[X]}
    {a b c d z u v w J : K} {i j n m : ℕ}
    {F G H U V M : (ResidueField R)[X]} {r s t : ResidueField R}
open GD

theorem at_zero (ha : A ≠ 0) (hz : A.rootMultiplicity z = n) :
    (taylor z A).coeff n ≠ 0 ∧ ∀ i < n, (taylor z A).coeff i = 0 := by
  obtain ⟨T,he,ht⟩ := order_factor ha z
  rw [hz] at he
  have hx : taylor z A = X^n*taylor z T := by
    rw [he,taylor_apply,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,taylor_apply]
  rw [hx,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,taylor_coeff_zero]
  exact ⟨ht,fun i hi => by rw [coeff_X_pow_mul',ite_eq_right hi.not_ge]⟩

theorem zero_rows (ha : A ≠ 0) (hz : A.rootMultiplicity 0 = n) :
    ∀ i < n, A.coeff i = 0 := by simpa using (at_zero ha hz).2

theorem lift [IsAlgClosed K] (ha : RedPoly R A F) (hf : F ≠ 0) (hr : F.IsRoot r) :
    ∃ z, Red R z r ∧ A.IsRoot z := by
  induction hn : A.natDegree using Nat.strong_induction_on generalizing A F with
  | h n ih =>
    have ha' : A ≠ 0 := fun e => hf (ha.eq (Red.zero R).const (by rw [e,map_zero]) |>.trans (map_zero _))
    have hd := ((rootMultiplicity_pos hf).mpr hr).trans_le ((order_le_degree F r).trans (ha.degree hn.le))
    obtain ⟨a,hh⟩ := IsAlgClosed.exists_root A (by rw [degree_eq_natDegree ha',hn]; exact_mod_cast hd.ne')
    obtain ⟨T,hT⟩ := dvd_iff_isRoot.mpr hh
    have ht : T ≠ 0 := fun e => ha' (by rw [hT,e,mul_zero])
    have ht' := hn
    rw [hT,natDegree_mul (X_sub_C_ne_zero _) ht,natDegree_X_sub_C] at ht'
    by_cases he : a ∈ R
    · obtain ⟨s,hs⟩ := Red.exists_of_mem he
      by_cases hq : r = s
      · exact ⟨a,hq.symm ▸ hs,hh⟩
      obtain ⟨G,hG,hg⟩ := ((RedPoly.var R).sub hs.const).cancel (X_sub_C_ne_zero _) ha hT
      have hgn : G ≠ 0 := fun hz => hf (by rw [hg,hz,mul_zero])
      rw [hg,IsRoot.def,eval_mul,eval_sub,eval_X,eval_C] at hr
      obtain ⟨z,hz,hu⟩ := ih _ (show T.natDegree < n by omega) hG hgn
        ((mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr hq)) rfl
      exact ⟨z,hz,by rw [hT,IsRoot.def,eval_mul,hu,mul_zero]⟩
    have han : a ≠ 0 := fun e => he (e.symm ▸ R.zero_mem)
    have hv := ((Red.reciprocal he).const.mul (RedPoly.var R)).sub (RedPoly.one R)
    rw [map_zero,zero_mul,zero_sub] at hv
    have hu : A = (C a⁻¹*X-1)*(C a*T) := by
      have hc : C a⁻¹*C a = 1 := by rw [← map_mul,inv_mul_cancel₀ han,map_one]
      rw [hT]; linear_combination -X*T*hc
    obtain ⟨G,hG,hg⟩ := hv.cancel (neg_ne_zero.mpr one_ne_zero) ha hu
    have hgn : G ≠ 0 := fun hz => hf (by rw [hg,hz,mul_zero])
    have hGr : G.IsRoot r := by simpa [hg,IsRoot.def] using hr
    obtain ⟨z,hz,hq⟩ := ih _ (show (C a*T).natDegree < n from
      (natDegree_C_mul_le ..).trans_lt (by omega)) hG hgn hGr rfl
    exact ⟨z,hz,by rw [hu,IsRoot.def,eval_mul,hq,mul_zero]⟩

end J2.Integral364
