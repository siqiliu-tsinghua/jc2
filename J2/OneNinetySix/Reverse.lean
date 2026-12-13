module

public import J2.OneNinetySix.Input
public import J2.Cover.Flip

/-! # The reciprocal coordinate and the bounds of the quartic and septic -/

@[expose] public section
noncomputable section
namespace J2.OneNinetySix
open MvPolynomial TwoRoots OneForty Cover Sixfold.Last.Test

variable {K : Type*} [Field K] {P Q U V L : Plane K} {a t b c d r : K} {e : ℕ}

def drift (t c d : K) := y K - C t*x K^4 + C c*x K^3 + C d*x K^2

def undo (c d : K) := y K - C c*x K^3 - C d*x K^2

def moved (t c d : K) (e : ℕ) (F : Plane K) := subst (x K) (drift t c d) (flip 4 e F)

structure Shape (P : Plane K) (e : ℕ) (c d : K) : Prop where
  degree : Bound ordinary P e
  reg : Bound (inward 4 1) (subst (x K) (undo c d) P) (-(e:ℤ))
  lead : entry P 0 e ≠ 0

theorem Region.bound (g : Region P e) : Bound (flipDir 4) P e := by
  intro i hi
  have h := g.inner i hi
  rw [wt_dir] at h
  rw [flipDir,wt_mixed]
  norm_num
  omega

theorem Region.lead (g : Region P e) (t c d : K) : entry (moved t c d e P) 0 e ≠ 0 := by
  have hb : border (moved t c d e P) = border (flip 4 e P) := by
    simp [moved,drift,border_subst]
  rw [entry,← border_coeff,hb,border_coeff,← entry,entry_flip g.bound (j := e*3) (by omega)]
  exact g.corner

theorem Region.reg (g : Region P e) (t c d : K) :
    Bound (inward 4 1) (subst (x K) (undo c d) (moved t c d e P)) (-(e:ℤ)) := by
  have hb : Bound (inward 4 1) (flip 4 e P) (-(e:ℤ)) := by
    intro i hi
    obtain ⟨m,hm,rfl⟩ := reindex_hit hi
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (g.bound _ hm)),
      flipDir,wt_mixed]
    norm_num
  have he : subst (x K) (undo c d) (moved t c d e P) =
      subst (x K) (y K-C t*x K^4) (flip 4 e P) := by
    simp only [undo,moved,drift,subst_subst,map_add,map_sub,map_mul,map_pow,subst_x,subst_y,subst_C]
    congr 2
    ring
  rw [he]
  exact hb.subst (bound_x _ _) ((bound_y _ _).sub ((((bound_x _ _).pow 4).C_mul _).mono (by decide)))

open Sixfold.Last (Test tail)

theorem argument (h : Test 2 a t b c d r U V L) :
    ((axisT U)^4)⁻¹ *
    atPair (base K) (axisT U) ((embed K (x K)^2)⁻¹*embed K V)
      (drift t c (tail a t b c d)) = axisZ L t := by
  have hu := (map_ne_zero_iff _ (inj K)).mpr h.un
  have hx := sx_ne K
  have hw := congrArg (embed K) h.width
  simp only [map_mul,map_pow,map_sub] at hw
  simp only [drift,map_add,map_sub,map_mul,map_pow,at_x,at_y,at_C,axisT,axisZ,base,RingHom.comp_apply]
  field_simp
  linear_combination embed K (x K)^2 * hw

theorem Side.shape [CharZero K] (g : Side P e a t b c d) (ha : a ≠ 0) (he : 0 < e)
    (h : Test 2 a t b c d r U V L) :
    Shape (moved t c (tail a t b c d) e (result a t b e P)) e c (tail a t b c d) := by
  have hg := g.region ha he
  refine ⟨?_,hg.reg _ _ _,hg.lead _ _ _⟩
  obtain ⟨S,hS⟩ := h.out_eval g.cover g.reg
  change atPair (base K) (axisZ L t) (axisT U) (result a t b e P) = embed K S at hS
  have hu : axisT U ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero _ (sx_ne K)))
    ((map_ne_zero_iff _ (inj K)).mpr h.un)
  have hh : readAt (dir 2 2) (moved t c (tail a t b c d) e (result a t b e P)) U V =
      embed K (x K)^(-(↑(2*e:ℕ):ℤ))*embed K (U^e*S) := by
    rw [readAt,dir_zero,dir_one,zpow_neg,show (2:ℤ) = ↑(2:ℕ) by rfl,zpow_natCast,moved,at_subst,at_x,
      at_flip hg.bound _ hu,argument h,hS,map_mul,map_pow,zpow_neg,zpow_natCast,axisT,mul_pow,
      inv_pow,← pow_mul,mul_assoc]
  have hb := probe_bound (by decide : dir 2 2 0 ≠ 0) (one_ne_zero : (1:K) ≠ 0) one_ne_zero
    (by rw [h.unit,map_one]) (by rw [h.linear,map_one,one_mul]) hh
  intro i hi
  have ht := hb _ hi
  rw [wt_dir] at ht
  rw [wt_ordinary,degree_pair]
  omega

end J2.OneNinetySix
