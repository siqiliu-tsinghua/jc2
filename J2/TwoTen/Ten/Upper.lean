module

public import J2.TwoTen.Ten.HeavyFace
public import J2.TwoTen.Ten.LightSlope
public import J2.Light.Reflect
public import J2.Local.Unpad

/-! # The upper edge of the final chart -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {s r E : ℕ} {B z c a m : K}

theorem back_entry (h : Bound (axis 0) P r) {i : ℕ} (hi : i ≤ r) (j : ℕ) :
    entry (back r P) (r-i) j = entry P i j := by
  unfold back
  rw [show axis 0 = dir 1 0 by funext v; fin_cases v <;> rfl] at h ⊢
  exact h.reindex_entry (by omega)

theorem back_row (h : Bound (axis 0) P r) : coeffX P r = border (back r P) := by
  ext j
  rw [coeffX_coeff,border_coeff]
  simpa [entry] using (back_entry h (le_refl r) j).symm

open MvPolynomial in
theorem back_shift (h : Bound (axis 0) P r) (B : K) :
    back r (center B P) = center B (back r P) := by
  have hx : reindex (axis 0) (axis 0 0) 1 (x K) = 1 := by
    rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp [axis,wt_pair]
  have hy : reindex (axis 0) (axis 0 1) 1 (y K) = y K := by
    rw [show y K = monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term]
    simp [axis,wt_pair,monomial_pair]
  rw [center,back,h.reindex_subst (bound_x K (axis 0)) (bound_center (by decide) B) hx,
    map_add,hy,reindex_C]
  simp [axis,back]

structure Upper (s : ℕ) (B z : K) (P : Plane K) : Prop where
  small : Bound (axis 0) P ↑(2*s)
  large : Bound (axis 1) P ↑(6*s)
  slope : Bound (inward 1 3) (center B (back (2*s) P)) (-(5*(s:ℤ)))
  edge : border (back (2*s) P) = (C (z^2)*X*(X-C B)^5)^s

namespace Upper
variable (h : Upper s B z P)
include h

theorem weight : Bound (dir 1 3) (atZ (6*s) B P) ↑(7*s) := by
  have hp : Bound (axis 0) (center B P) ↑(2*s) :=
    h.small.subst (bound_x K _) (bound_center (by decide) B)
  have hh := h.slope
  rw [← back_shift h.small] at hh
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  have ht := hp _ hv
  rw [wt_axis] at ht
  have hv' : idx (2*s-v 0) (v 1) ∈ (back (2*s) (center B P)).support := by
    rw [MvPolynomial.mem_support_iff,← entry,back_entry hp (by omega),
      entry,show idx (v 0) (v 1) = v from exp_ext (by simp) (by simp)]
    exact MvPolynomial.mem_support_iff.mp hv
  have hw := hh _ hv'
  have hb : Bound (axis 1) (center B P) ↑(6*s) :=
    h.large.subst (bound_x K _) (bound_center (by decide) B)
  have hh' := hb _ hv
  rw [wt_axis] at hh'
  rw [wt_inward,idx_left,idx_right] at hw
  rw [wt_dir,idx_left,idx_right,wt_axis]
  omega

theorem height : Bound (axis 1) (atZ (6*s) B P) ↑(2*s) :=
  (show Bound (axis 0) (center B P) ↑(2*s) from
    h.small.subst (bound_x K _) (bound_center (by decide) B)).cross_bound _

theorem top (hz : z ≠ 0) :
    slice (atZ (6*s) B P) (2*s) = (C (z^2)*(1+C B*X))^s := by
  have hb : Bound (axis 1) (center B P) ↑(6*s) :=
    h.large.subst (bound_x K _) (bound_center (by decide) B)
  rw [atZ,hb.cross_slice,coeffX_center,back_row h.small,h.edge,pow_comp,mul_comp,
    mul_comp,C_comp,X_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  have he : ((C (z^2)*(X+C B)*X^5)^s).natDegree = 6*s := by
    rw [natDegree_pow,natDegree_mul (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hz))
      (monic_X_add_C B).ne_zero) (pow_ne_zero _ X_ne_zero),
      natDegree_C_mul (pow_ne_zero _ hz),natDegree_X_add_C,natDegree_X_pow]
    omega
  rw [← he,← reverse,reverse_pow,reverse_mul_X_pow,reverse_mul_of_domain,reverse_C,
    reverse_add_C,natDegree_X,pow_one]
  have hx : (X : Polynomial K).reverse = 1 := by simpa using reverse_mul_X_pow (C (1 : K)) 1 |>.trans (reverse_C _)
  rw [hx]

end Upper

def tableOf (E : ℕ) (B c a m : K) (P : Plane K) :=
  reindex (inward 3 1) (-↑E) 1 (translated c a m (atZ E B P))

def LowSide (E : ℕ) (B c a m : K) (P : Plane K) : Prop :=
  Bound (inward 3 1) (translated c a m (atZ E B P)) (-↑E)

theorem LowSide.eqn (h : LowSide E B c a m P) :
    x K^E*tableOf E B c a m P = subst (x K) (near c a m) (atZ E B P) := by
  have he : zoom 3 1 (translated c a m (atZ E B P)) = x K^E*tableOf E B c a m P := zoom_eq h
  rw [← he,zoom,pow_one,translated,subst_subst,subst_x,shift,map_add,map_add,map_add,map_mul,
    map_mul,map_pow,subst_y,subst_C,subst_C,subst_C,subst_x]
  congr 2
  unfold near
  ring

theorem shift_bound {w : Weight} (h₀ : 0 ≤ w 1) (h₁ : w 0 ≤ w 1) (h₂ : 2*w 0 ≤ w 1)
    (c a m : K) : Bound w (shift c a m) (w 1) :=
  ((bound_center h₀ _).add (((bound_C _ _).mul (bound_x K _)).mono (by omega))).add
    (((bound_C _ _).mul ((bound_x K _).pow 2)).mono (by omega))

namespace Upper

variable (h : Upper s B z P)
include h

theorem width (hl : LowSide (6*s) B c a m P) :
    Bound (axis 0) (tableOf (6*s) B c a m P) s := by
  rw [show axis 0 = dir 1 0 by funext i; fin_cases i <;> rfl]
  have ht : Bound (dir 1 (3+0)) (translated c a m (atZ (6*s) B P)) ↑(7*s) :=
    h.weight.subst (bound_x _ _) (shift_bound (by decide) (by decide) (by decide) c a m)
  exact (Bound.unpad hl ht).mono (by omega)

theorem high (c a m : K) :
    Bound (axis 1) (tableOf (6*s) B c a m P) ↑(2*s) :=
  reindex_y _ (h.height.subst (bound_x _ _)
    (shift_bound (by decide) (by decide) (by decide) c a m))

theorem row (hz : z ≠ 0) (hl : LowSide (6*s) B c a m P) :
    slice (tableOf (6*s) B c a m P) (2*s) = (C (z^2)*(1+C B*X))^s := by
  have he : shift c a m = moveY (-(C c+C a*X+C m*X^2)) := by
    simp [shift,moveY]
    ring
  have hh : slice (translated c a m (atZ (6*s) B P)) (2*s) = (C (z^2)*(1+C B*X))^s := by
    rw [translated,he,h.height.slice_moveY,h.top hz]
  rw [← hh]
  have ht : zoom 3 1 (translated c a m (atZ (6*s) B P)) =
      x K^(6*s)*tableOf (6*s) B c a m P := zoom_eq hl
  ext i
  rw [slice_coeff,slice_coeff,← entry_pad (tableOf (6*s) B c a m P) i (2*s) (6*s),← ht]
  simpa only [one_mul,show 3*(2*s) = 6*s by omega] using
    entry_zoom 3 (by decide : 0 < 1) (translated c a m (atZ (6*s) B P)) i (2*s)

end Upper

end J2.TwoTen.Ten
