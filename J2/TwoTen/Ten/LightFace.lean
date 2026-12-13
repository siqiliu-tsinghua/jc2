module

public import J2.TwoTen.Ten.Source
public import J2.Local.Reflect

/-! # The light root in the inverted chart -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open Residue Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {E r : ℕ} {δ z : K}

open MvPolynomial in
theorem Box.middle_top (h : Box P E r δ) :
    slice (middle E P) E = (border P).reflect (2*E) := by
  have hp : Bound ordinary P (↑(2*E:ℕ)) := by
    intro m hm
    have hh := h.degree m hm
    rw [wt_dir] at hh
    rw [wt_ordinary,degree_pair]
    omega
  rw [← hp.turn_border_eq]
  ext i
  rw [slice_coeff,border_coeff,entry,P.as_sum,middle,back,map_sum,map_sum,map_sum,MvPolynomial.coeff_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hv := h.side d hd
  rw [wt_axis] at hv
  rw [reindex_monomial,reindex_monomial,turn_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial,
    wt_mixed,idx_left,idx_right,wt_axis,wt_ordinary,degree_pair]
  simp only [idx_eq_iff]
  split_ifs <;> first | rfl | exfalso; omega

theorem shift_top (h : Bound (axis 1) P E) (t : K) : slice (center t P) E = slice P E := by
  have he : y K+MvPolynomial.C t = moveY (-(C t)) := by simp [moveY]
  rw [center,he,h.slice_moveY]

theorem Box.chart_top (h : Box P E r δ) :
    slice (chart E δ P) E = (border P).reflect (2*E) := by
  rw [← h.middle_top,← shift_top h.height δ]
  ext i
  rw [slice_coeff,slice_coeff,← entry_pad (chart E δ P) i E E]
  have he : zoom 1 1 (center δ (middle E P)) = x K^E*chart E δ P := zoom_eq h.low
  rw [← he]
  simpa using entry_zoom 1 (by decide : 0 < 1) (center δ (middle E P)) i E

open MvPolynomial in
theorem atZ_border (h : Bound (axis 1) P E) (B : K) :
    border (atZ E B P) = slice P E := by
  rw [← shift_top h B]
  have hb : Bound (axis 1) (center B P) E :=
    h.subst (bound_x _ _) ((bound_y _ _).add ((bound_C _ _).mono (by decide)))
  ext i
  rw [border_coeff,slice_coeff,entry,atZ,(center B P).as_sum,map_sum,MvPolynomial.coeff_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hv := hb d hd
  rw [wt_axis] at hv
  rw [reindex_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial,wt_axis]
  have hh : idx ((E:ℤ)-d 1).toNat (d 0) = idx 0 i ↔ d = idx i E := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨he,rfl⟩
      exact exp_ext (by simp) (by rw [idx_right]; omega)
    · rintro rfl
      simp
  simp only [hh]

theorem Box.light_border (h : Box P E r δ) (hp : (border P).natDegree = 2*E) (B : K) :
    border (atZ E B (chart E δ P)) = (border P).reverse := by
  rw [atZ_border h.large,h.chart_top,reverse,hp]

theorem Box.light {s : ℕ} (h : Box P E r δ) (hz : z ≠ 0) (he : (border P).natDegree = 2*E)
    (hp : border P = (X^10*(X+C z)^2)^s) (hr : s*2 = r) (B : K) :
    Starts (center (-z)⁻¹ (atZ E B (chart E δ P))) r := by
  have ho : (border P).rootMultiplicity (-z) = r := by
    have hn : X^10*(X+C z)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ (monic_X_add_C z).ne_zero)
    classical
    rw [hp,order_pow hn,rootMultiplicity_mul hn,rootMultiplicity_eq_zero (by simp [IsRoot,hz]),
      zero_add,← sub_neg_eq_add,← map_neg,order_pow (X_sub_C_ne_zero _),rootMultiplicity_X_sub_C,
      ite_eq_left rfl,mul_one,hr]
  have hn : border P ≠ 0 := hp.trans_ne (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ (monic_X_add_C z).ne_zero)))
  apply row_center_starts
  · rw [h.light_border he,Ne,reverse_eq_zero]; exact hn
  · rw [h.light_border he,order_reverse _ (neg_ne_zero.mpr hz),ho]

end J2.TwoTen.Ten
