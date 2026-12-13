module

public import J2.GD.Jet.Clock

/-! # Two nonzero centers and one extra root of a degree-four clock -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] {f S : Polynomial K} {w t : K}

theorem three_factor (h₀ : S.IsRoot 0) (hw : S.IsRoot w) (ht : S.IsRoot t)
    (wn : w ≠ 0) (tn : t ≠ 0) (tw : t ≠ w) : X*(X-C w)*(X-C t) ∣ S := by
  obtain ⟨A,hA⟩ := dvd_iff_isRoot.mpr h₀
  rw [map_zero,sub_zero] at hA
  rw [IsRoot,hA,eval_mul,eval_X] at hw
  obtain ⟨B,hB⟩ := dvd_iff_isRoot.mpr (show A.IsRoot w from (mul_eq_zero.mp hw).resolve_left wn)
  rw [IsRoot,hA,hB,eval_mul,eval_X,eval_mul,eval_sub,eval_X,eval_C] at ht
  obtain ⟨U,hU⟩ := dvd_iff_isRoot.mpr (show B.IsRoot t from
    (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left tn)).resolve_left (sub_ne_zero.mpr tw))
  exact ⟨U,by rw [hA,hB,hU]; ring⟩

variable [CharZero K]

theorem pair {m n a r s : ℕ} {c : K} (h : Clock m n f S c) (hf : f.Monic)
    (hd : m*f.natDegree = n*4) (ha : 0 < a) (hr : 0 < r) (hs' : 0 < s)
    (he : f = X^a*(X-C w)^r*(X-C t)^s) (wn : w ≠ 0) (tn : t ≠ 0) (tw : t ≠ w) :
    ∃ b : K, ∀ j : ℕ, 0 < j → j < 3 →
      ((m:K)*r-n)*w^j+((m:K)*s-n)*t^j = (n:K)*b^j := by
  have hp := Nat.pos_of_mul_pos_left (show 0 < m*f.natDegree from
    hd.symm ▸ Nat.mul_pos h.den (by decide : 0 < 4))
  have hh := h.normalize
  rw [show unitLeading f = f by rw [unitLeading,hf.leadingCoeff,inv_one,map_one,mul_one]] at hh
  have hm := unit_monic h.nonzero
  have factor : X*(X-C w)*(X-C t) ∣ unitLeading S :=
    three_factor (hh.at_root (by simp [he,ha.ne'])).1 (hh.at_root (by simp [he,hr.ne'])).1
      (hh.at_root (by simp [he,hs'.ne'])).1 wn tn tw
  have hm' := (monic_X.mul (monic_X_sub_C w)).mul (monic_X_sub_C t)
  have h₃ : (X*(X-C w)*(X-C t)).natDegree = 3 := by
    rw [(monic_X.mul (monic_X_sub_C w)).natDegree_mul (monic_X_sub_C t),
      monic_X.natDegree_mul (monic_X_sub_C w),natDegree_X,natDegree_X_sub_C,natDegree_X_sub_C]
  have hs : 1 < (unitLeading S).natDegree := by
    have := natDegree_le_of_dvd factor hm.ne_zero
    omega
  have h₄ : (unitLeading S).natDegree = 4 :=
    Nat.mul_left_cancel h.den ((hh.degree hp hs).symm.trans hd)
  obtain ⟨g,hg⟩ := factor
  have hgm := hm'.of_mul_monic_left (show (_*g).Monic by rwa [← hg])
  have hd' : g.natDegree = 1 := by rw [hg,hm'.natDegree_mul hgm,h₃] at h₄; omega
  let b := -g.coeff 0
  have hb : g = X-C b := by unfold b; rw [map_neg,sub_neg_eq_add,← hgm.eq_X_add_C hd']
  rw [hb] at hg
  refine ⟨b,fun j hj hl => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have ht := hh.jet hf hm hp hs
  rw [h₄,he,hg] at ht
  have hi : i+1 < 3 := hl
  have h₁ := (((log_X (K := K) 3).power a).product ((log_pole w 3).power r)).product
    ((log_pole t 3).power s)
  have h₂ := (((log_X (K := K) 3).product (log_pole w 3)).product (log_pole t 3)).product
    (log_pole b 3)
  have hx := ht.logs h₁ h₂ hi
  simp only [coeff_add,coeff_natCast_mul,coeff_zero,pole_coeff _ hi] at hx
  rw [mul_zero,zero_add] at hx
  simp only [Nat.succ_eq_add_one]
  linear_combination hx

end J2.GD
