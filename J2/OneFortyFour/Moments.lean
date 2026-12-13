module

public import J2.GD.Jet.Clock

/-! # The four GD moments for two triples and two simple roots -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.OneFortyFour
open GD

variable {K : Type*} [Field K] {f S : Polynomial K} {x y z a b : K}

theorem four_factor (h₀ : S.IsRoot 0) (hx : S.IsRoot x) (ha : S.IsRoot a) (hb : S.IsRoot b)
    (xn : x ≠ 0) (an : a ≠ 0) (bn : b ≠ 0) (ax : a ≠ x) (bx : b ≠ x) (ab : a ≠ b) :
    X*(X-C x)*(X-C a)*(X-C b) ∣ S := by
  obtain ⟨A,hA⟩ := dvd_iff_isRoot.mpr h₀
  rw [map_zero,sub_zero] at hA
  rw [IsRoot,hA,eval_mul,eval_X] at hx
  obtain ⟨B,hB⟩ := dvd_iff_isRoot.mpr (show A.IsRoot x from (mul_eq_zero.mp hx).resolve_left xn)
  rw [IsRoot,hA,hB,eval_mul,eval_X,eval_mul,eval_sub,eval_X,eval_C] at ha
  obtain ⟨T,hT⟩ := dvd_iff_isRoot.mpr (show B.IsRoot a from
    (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left an)).resolve_left (sub_ne_zero.mpr ax))
  rw [IsRoot,hA,hB,hT,eval_mul,eval_X,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C] at hb
  obtain ⟨U,hU⟩ := dvd_iff_isRoot.mpr (show T.IsRoot b from
    (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left bn)).resolve_left
      (sub_ne_zero.mpr bx))).resolve_left (sub_ne_zero.mpr ab.symm))
  exact ⟨U,by rw [hA,hB,hT,hU]; ring⟩

theorem quadratic [IsAlgClosed K] (h : f.Monic) (hd : f.natDegree = 2) :
    ∃ y z : K, f = (X-C y)*(X-C z) := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root f (by rw [degree_eq_natDegree h.ne_zero,hd]; decide)
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr hy
  have hm := (monic_X_sub_C y).of_mul_monic_left (show ((X-C y)*g).Monic by rwa [← hg])
  rw [hg,(monic_X_sub_C y).natDegree_mul hm,natDegree_X_sub_C] at hd
  refine ⟨y,-g.coeff 0,?_⟩
  rw [hg,map_neg,sub_neg_eq_add,← hm.eq_X_add_C (by omega)]

variable [CharZero K] [IsAlgClosed K]

theorem four_moments (h : Clock 3 4 f S 1) (hf : f.Monic) (hd : f.natDegree = 8)
    (he : f = (X-C a)^3*((X-C b)^3*(X*(X-C x))))
    (xn : x ≠ 0) (an : a ≠ 0) (bn : b ≠ 0) (ax : a ≠ x) (bx : b ≠ x) (ab : a ≠ b) :
    ∃ y z : K, ∀ j : ℕ, 0 < j → j < 5 → 5*(a^j+b^j)-x^j = 4*(y^j+z^j) := by
  have hh := h.normalize
  rw [show unitLeading f = f by rw [unitLeading,hf.leadingCoeff,inv_one,map_one,mul_one]] at hh
  have hm := unit_monic h.nonzero
  have factor : X*(X-C x)*(X-C a)*(X-C b) ∣ unitLeading S :=
    four_factor (hh.at_root (by simp [he])).1 (hh.at_root (by simp [he])).1
      (hh.at_root (by simp [he])).1 (hh.at_root (by simp [he])).1 xn an bn ax bx ab
  have hm' := ((monic_X.mul (monic_X_sub_C x)).mul (monic_X_sub_C a)).mul (monic_X_sub_C b)
  have h₄ : (X*(X-C x)*(X-C a)*(X-C b)).natDegree = 4 := by
    rw [((monic_X.mul (monic_X_sub_C x)).mul (monic_X_sub_C a)).natDegree_mul (monic_X_sub_C b),
      (monic_X.mul (monic_X_sub_C x)).natDegree_mul (monic_X_sub_C a),
      monic_X.natDegree_mul (monic_X_sub_C x),natDegree_X,natDegree_X_sub_C,
      natDegree_X_sub_C,natDegree_X_sub_C]
  have hs : 1 < (unitLeading S).natDegree := by
    have := natDegree_le_of_dvd factor hm.ne_zero
    omega
  have h₆ : (unitLeading S).natDegree = 6 := by
    have := hh.degree (by omega) hs
    omega
  obtain ⟨g,hg⟩ := factor
  have hgm := hm'.of_mul_monic_left (show (_*g).Monic by rwa [← hg])
  have hd' : g.natDegree = 2 := by
    rw [hg,hm'.natDegree_mul hgm,h₄] at h₆
    omega
  obtain ⟨y,z,rfl⟩ := quadratic hgm hd'
  refine ⟨y,z,fun j hj hl => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have ht := hh.jet hf hm (by omega) hs
  rw [h₆,he,hg] at ht
  have hi : i+1 < 5 := hl
  have h₁ := (log_X (K := K) 5).product (log_pole x 5)
  have h₂ := ((log_pole a 5).power 3).product (((log_pole b 5).power 3).product h₁)
  have h₃ := ((h₁.product (log_pole a 5)).product (log_pole b 5)).product
    ((log_pole y 5).product (log_pole z 5))
  have hx := ht.logs h₂ h₃ hi
  simp only [coeff_add,coeff_natCast_mul,coeff_zero,pole_coeff _ hi] at hx
  norm_num at hx
  simp only [Nat.succ_eq_add_one]
  linear_combination hx

end J2.OneFortyFour
