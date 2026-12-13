module

public import J2.ThreeFives.Pad
public import J2.Cover.Flip

/-! # Rectangular support and the lowest degrees at the fixed old ordinate -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open MvPolynomial Cover TwoRoots

variable {K : Type*} [Field K] {P Q T U V : Plane K} {E F e r s i j : ℕ} {z t L d J : K}
    {a c : K} {n m : ℕ}

def unbend (d : K) (U : Plane K) := subst (x K) (shiftY 1 (-d)) U

def invertK (e : ℕ) (T : Plane K) := reindex (dir 1 0) e 1 T

structure Rect (U : Plane K) (e : ℕ) (d : K) : Prop where
  low : Bound (inward 2 1) U (-(e:ℤ))
  width : Bound (axis 1) U (↑(e*3:ℕ))
  edge : idx 0 (e*3) ∈ U.support
  height : Bound (axis 0) (unbend d U) e

namespace Triangle
variable (h : Triangle P e)
include h

theorem flip_bound : Bound (flipDir 2) P e := by
  intro l hl
  have hh := h.last _ hl
  rw [flipDir,wt_mixed]
  rw [wt_dir] at hh
  omega

theorem y_bound : Bound (axis 1) P (↑(e*8:ℕ)) := by
  intro l hl
  have := h.degree _ hl
  rw [wt_ordinary,degree_pair] at this
  rw [wt_axis]; omega

theorem pad_bound : Bound (axis 0) (pad (e*8) d P) (↑(e*8:ℕ)+e) := by
  have hb : Bound (dir 1 2) (pole (e*8) P) (↑(e*8:ℕ)+e) := by
    intro l hl
    obtain ⟨v,hv,rfl⟩ := reindex_hit hl
    have hh := h.last _ hv
    have hu := h.y_bound _ hv
    rw [wt_dir] at hh
    rw [wt_axis] at hu
    rw [wt_dir,idx_left,idx_right,wt_mixed]
    omega
  refine hb.subst (bound_x _ _) ?_
  have hh : Bound (axis 0) (x K*y K-C d) 1 :=
    ((bound_x _ _).mul (bound_y _ _)).sub ((bound_C _ _).mono (by decide))
  exact (bound_x _ _).mul hh

theorem height (he : pad (e*8) d P = x K^(e*8)*T) : Bound (dir 1 0) T e := by
  have hb := h.pad_bound (d := d)
  rw [he] at hb
  rw [show dir 1 0 = axis 0 by funext i; fin_cases i <;> simp [axis]]
  exact hb.unpad_x.mono (by omega)

theorem inverse (he : pad (e*8) d P = x K^(e*8)*T) :
    unbend d (flip 2 e P) = invertK e T := by
  have hx := sx_ne K
  apply inj K
  conv_rhs => rw [← at_self (embed K),invertK,at_reindex (h.height he) _ hx,dir_zero,
    dir_one,zpow_natCast,zpow_neg_one,neg_zero,zpow_zero,one_mul,pad_at h.y_bound he _
    (inv_ne_zero hx),inv_inv]
  rw [unbend,map_subst,at_flip h.flip_bound _ hx,shiftY,map_add,map_mul,map_pow,map_neg,pow_one]
  congr 3
  simp only [RingHom.comp_apply,map_neg]
  field_simp
  ring

theorem rect (he : pad (e*8) d P = x K^(e*8)*T) : Rect (flip 2 e P) e d := by
  refine ⟨?_,?_,?_,?_⟩
  · intro l hl
    obtain ⟨v,hv,rfl⟩ := reindex_hit hl
    rw [wt_inward,idx_left,idx_right,flipDir,wt_mixed]
    omega
  · intro l hl
    obtain ⟨v,hv,rfl⟩ := reindex_hit hl
    have hh := h.degree _ hv
    have hu := h.last _ hv
    rw [wt_ordinary,degree_pair] at hh
    rw [wt_dir] at hu
    rw [wt_axis,idx_right]
    omega
  · rw [mem_support_iff,← entry,entry_flip h.flip_bound (j := e*5) (by omega)]
    exact h.edge
  rw [h.inverse he,show axis 0 = dir 1 0 by funext i; fin_cases i <;> simp [axis]]
  exact (h.height he).invert_level

end Triangle

end J2.ThreeFives
