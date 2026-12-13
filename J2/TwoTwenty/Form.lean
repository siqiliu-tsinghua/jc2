module

public import J2.TwoTwenty.Source
public import J2.TwoTen.Ten.Form
public import J2.Good.Dilation

/-! # A pair of polynomial tables reversed in the short coordinate -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial Residue TwoTen.Ten

variable {K : Type*} [Field K] {P Q R : Plane K} {r s : ℕ} {δ z J : K}

structure Sheet (r : ℕ) (z δ : K) (P : Plane K) : Prop where
  width : Bound (axis 0) P r
  height : Bound (axis 1) P ↑(r*5:ℕ)
  low : Bound (inward 2 1) (move (-δ) P) (-↑r)
  top : slice P (r*5) = (X+C z)^r

structure Form (r s : ℕ) (P Q : Plane K) (δ J : K) : Prop where
  left : Sheet r 1 δ P
  right : Sheet s 1 δ Q
  jn : J ≠ 0
  equation : localJac r s P Q = MvPolynomial.C J*(y K+MvPolynomial.C δ*x K)^3

def rowChart (r : ℕ) (δ : K) (P : Plane K) := back r (chart (r*5) δ P)

open MvPolynomial in
theorem row_low (h : Box P (r*5) r δ) :
    Bound (inward 2 1) (move (-δ) (rowChart r δ P)) (-↑r) := by
  rw [rowChart,h.reverse_chart,move,move,subst_subst,subst_x,shiftY,shiftY,map_add,
    map_mul,subst_C,map_pow,subst_x,subst_y,map_neg,neg_mul,add_assoc,neg_add_cancel,add_zero,subst_id]
  intro m hm
  obtain ⟨a,ha,rfl⟩ := reindex_hit hm
  obtain ⟨d,_,h₁,h₂⟩ := h.middle_hit ha
  rw [wt_inward,idx_left,idx_right,wt_ordinary,degree_pair]
  omega

theorem sheet (h : Box P (r*5) r δ) (hf : border P = (X^9*(X+C z))^r) :
    Sheet r z δ (rowChart r δ P) := by
  have hw : Bound (axis 0) (rowChart r δ P) r := back_bound h.small
  refine ⟨hw,reindex_y _ h.large,row_low h,?_⟩
  ext i
  by_cases hi : i ≤ r
  · have he := back_entry h.small (i := r-i) (by omega) (r*5)
    rw [Nat.sub_sub_self hi,← slice_coeff (chart _ _ _),h.chart_top,hf,coeff_reflect,
      revAt_le (by omega),show 2*(r*5)-(r-i) = i+9*r by omega,
      mul_pow,← pow_mul,coeff_X_pow_mul] at he
    rw [slice_coeff,rowChart,he]
  rw [slice_coeff,coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow,natDegree_X_add_C]; omega)]
  by_contra hn
  have hh := hw _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_axis,idx_left] at hh
  omega

def scaled (r : ℕ) (z : K) (P : Plane K) := dilate z 1 (z^r)⁻¹ P

theorem Sheet.normalize (h : Sheet r z δ P) (hz : z ≠ 0) :
    Sheet r 1 (δ*z) (scaled r z P) := by
  refine ⟨h.width.dilate _ _ _,h.height.dilate _ _ _,?_,?_⟩
  · have he : move (-(δ*z)) (scaled r z P) = scaled r z (move (-δ) P) := by
      simp only [scaled,dilate,move,map_mul,subst_C,subst_subst,subst_x,subst_y,shiftY,
        map_add,map_one,one_mul,pow_one,map_neg]
      rw [← neg_mul,mul_assoc]
    rw [he]
    exact h.low.dilate _ _ _
  have h₁ : slice (scaled r z P) (r*5) = C (z^r)⁻¹*Good.dilate z (slice P (r*5)) := by
    ext i
    rw [coeff_C_mul,Good.coeff_dilate,slice_coeff,slice_coeff,scaled,entry_dilate]
    ring
  rw [h₁,h.top,map_pow,map_add,Good.dilate_X,Good.dilate_C,map_one,
    show C z*X+C z = C z*(X+1) by ring,mul_pow,← map_pow,← mul_assoc,← map_mul,
    inv_mul_cancel₀ (pow_ne_zero _ hz),map_one,one_mul]

theorem form [CharZero K] [IsAlgClosed K] (g : Input r s P Q R z J) (hz : z ≠ 0)
    (hrs : r+s = 7) : ∃ (U V : Plane K) (d G : K), Form r s U V d G := by
  obtain ⟨A,B,W,δ,h,hp,hq⟩ := support g hz hrs
  have hj := h.equation
  rw [hrs] at hj
  have he := reversed_source hp.small hq.small hrs (chart_jac hp hq (by omega) hj)
  change localJac r s (rowChart r δ A) (rowChart s δ B) = _ at he
  refine ⟨_,_,_,(z^r)⁻¹*(z^s)⁻¹*J, (sheet hp h.first).normalize hz,
    (sheet hq h.second).normalize hz,mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hz))
      (inv_ne_zero (pow_ne_zero _ hz))) h.jn,?_⟩
  rw [scaled,scaled,localJac_dilate_eq,he]
  simp [mul_assoc]

end J2.TwoTwenty
