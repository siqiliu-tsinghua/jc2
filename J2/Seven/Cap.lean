module

public import J2.Seven.Outer

/-! # A bound on X-degree beyond the half-integral slope -/

@[expose] public section
noncomputable section
namespace J2.Seven
open Double

variable {K : Type*} [Field K] {P Q R : Plane K} {f : Polynomial K} {J : K}
  {w : Weight} {A : ℤ} {l : ℕ}

/-- An edge of slope strictly between 1/2 and 1 has no two
ordinates at distance one or two. -/
theorem three_gap (hw : 0 < w 1) (hx : w 1 < w 0) (hu : w 0 < 2*w 1) :
    Gaps 3 (faceCol w A P) := by
  intro i j hi hj hij
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) hi
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hd).2
  have h₂ := (mem_face_iff.mp ht).2
  rw [wt_pair,he] at h₁
  rw [wt_pair,ht'] at h₂
  have h₃ : (t 0:ℤ) < d 0 := lt_of_mul_lt_mul_right
    (by have := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hij) hw; omega) (by omega : 0 ≤ w 0)
  have h₄ : (i:ℤ)+1 < j := lt_of_mul_lt_mul_right (by
    linear_combination h₂.symm + h₁ + hx + mul_le_mul_of_nonneg_right
      (show (t 0:ℤ)+1 ≤ d 0 by omega) (by omega : 0 ≤ w 0)) hw.le
  have h₅ : (t 0:ℤ)+1 < d 0 := lt_of_mul_lt_mul_right (by
    linear_combination h₁.symm + h₂ + hu + mul_le_mul_of_nonneg_right
      (show (i:ℤ)+2 ≤ j by omega) hw.le) (by omega : 0 ≤ w 0)
  have h₆ : (i:ℤ)+2 < j := lt_of_mul_lt_mul_right (by
    linear_combination h₂.symm + h₁ + 2*hx + mul_le_mul_of_nonneg_right
      (show (t 0:ℤ)+2 ≤ d 0 by omega) (by omega : 0 ≤ w 0)) hw.le
  omega

open Polynomial in
theorem shape (h : Column 4 3 8 7 P Q f J) : ∃ α : K, α ≠ 0 ∧ f = X^7*(X-C α) := by
  obtain ⟨g,he,hg⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at he
  have hm := (monic_X_pow 7).of_mul_monic_left (show (X^7*g).Monic from he ▸ h.monic)
  have hd := h.deg
  rw [he,natDegree_mul (pow_ne_zero _ X_ne_zero) hm.ne_zero,natDegree_X_pow] at hd
  rw [← coeff_zero_eq_eval_zero] at hg
  exact ⟨-g.coeff 0,neg_ne_zero.mpr hg,by rw [map_neg,sub_neg_eq_add,← hm.eq_X_add_C (by omega),← he]⟩


variable [CharZero K] [IsAlgClosed K]
variable (h : Strip 4 3 8 7 5 P Q R f J)
include h

theorem half (hp : Level (dir 1 1) P 16) (hm : MonoRow (dir 1 1) P 16) :
    Level (dir 2 1) P 16 := by
  have hh := (hm.top (dir 2 1)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  by_contra hn
  obtain ⟨u,t,hu,ht,hb,d,hd,hlt⟩ := hp.next hh hn
  let v := blend (dir 1 1) (dir 2 1) u t
  have hx : v 0 = u+2*t := by simp [v,blend]; ring
  have hy : v 1 = u+t := by simp [v,blend]
  rw [show u*(↑(16:ℕ)*dir 1 1 1)+t*(↑(16:ℕ)*dir 2 1 1) =
      ↑(16:ℕ)*v 1 by rw [hy]; simp; ring] at hb hd
  have htop : Top v P (16*v 1) := top_of_mem hb (vertex h) (by simp [wt_idx])
  have hdeg : (faceCol v (16*v 1) P).natDegree = 16 :=
    Bound.faceCol_degree hb (vertex h) (by omega) (by omega)
  have hc : (faceCol v (16*v 1) P).coeff (d 1) ≠ 0 :=
    profile_mem (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0) (by omega) hd
  have hlow : (faceCol v (16*v 1) P).rootMultiplicity 0 < 16 := by
    rw [row_order_zero]
    apply (Polynomial.natTrailingDegree_le_of_ne_zero hc).trans_lt
    have hh := hp _ (mem_face_iff.mp hd).1
    norm_num [wt_dir] at hh hlt
    omega
  obtain ⟨z,_,hz,hz'⟩ := (three_gap (w := v) (by omega) (by omega) (by omega)).order_at_zero
    (htop.faceCol_ne (by omega)) (by omega)
  have := (outer h.toColumn).2 (by omega) (by omega) (by omega) htop z
  omega

theorem cap_after (hp : Level (dir 1 1) P 16) :
    ∃ U V R', Strip 4 3 8 7 5 U V R' f J ∧ Level (dir 1 1) U 16 ∧ Bound (axis 0) U 8 := by
  obtain ⟨z,k,hk,hz,ht,he⟩ := witness h (by decide) (by decide) (by decide) hp
  obtain ⟨S,hs⟩ := h.shear (l := 1) (by decide) (by decide) z
  have hb := hp.subst (bound_x _ _) (bound_shiftY (n := 1) (w := dir 1 1) (by decide) z)
  refine ⟨_,_,S,hs,hb,?_⟩
  rcases hk with rfl|rfl
  · have hh := he (by decide)
    norm_num at hh
    exact Bound.after_shear (b := 8) hp z hh
  · have hpure : PureRow (dir 1 1) P 16 z := full_multiplicity
      ((top_of_mem hp (vertex h) (by simp [wt_idx])).faceCol_ne (by decide))
      (hp.faceCol_degree (vertex h) (by decide) (by decide)) hz
    obtain ⟨hb',hm⟩ := hpure.translate hp (by decide) (n := 1) (by decide)
    have ht' := half hs hb' hm
    intro d hd
    have := ht' d hd
    rw [wt_axis]
    norm_num [wt_dir] at this
    omega

theorem cap :
    ∃ U V R', Strip 4 3 8 7 5 U V R' f J ∧ Bound (axis 0) U 8 ∧ Bound (axis 0) V 12 := by
  obtain ⟨_,_,_,h',hp⟩ := lower h (l := 5) (by decide) le_rfl h.table.first
  obtain ⟨U,V,S,hs,_,hu⟩ := cap_after h' hp
  exact ⟨U,V,S,hs,hu,(outer hs.toColumn).1.right (by decide) (by decide) (vertex hs) (by decide)
    hu hs.table.monic.bound⟩

end J2.Seven
