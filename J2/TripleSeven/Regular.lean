module

public import J2.TripleSeven.Input
public import J2.Residue.Unpad

/-! # The shifted degree bound without adjoining a square root -/

@[expose] public section
noncomputable section
namespace J2.TripleSeven
open MvPolynomial Cover OneForty Residue Sixfold TwoRoots

variable {K : Type*} [Field K] {P Q U V L : Plane K} {a t b c d J q : K} {e r s : ℕ}

def turn (e : ℕ) (P : Plane K) := reindex (mixed (-2) (-7)) e 0 P

def motion (t c d : K) := y K - C t*x K^7 + C c*x K^5 + C d*x K^3

theorem Region.turnBound (h : Region P e) : Bound (mixed (-2) (-7)) P e := by
  intro i hi
  have hw := h.inner i hi
  rw [wt_dir] at hw
  rw [wt_mixed]
  omega

theorem Region.fourBound (h : Region P e) : Bound (flipDir 4) P (↑(4*e:ℕ)) := by
  intro i hi
  have hw := h.inner i hi
  have hv := h.outer i hi
  rw [wt_dir] at hw hv
  rw [flipDir,wt_mixed]
  norm_num
  omega

theorem Region.pair (h : Region P e) (t c d : K) :
    subst (x K^2) (x K*y K) (OneNinetySix.moved t c d (4*e) P) =
      x K^(7*e)*subst (x K) (motion t c d) (turn e P) := by
  have hd : subst (x K^2) (x K*y K) (OneNinetySix.drift t c d) = x K*motion t c d := by
    simp only [OneNinetySix.drift,motion,map_add,map_sub,map_pow,map_mul,subst_y,subst_x,subst_C]
    ring
  rw [OneNinetySix.moved,subst_subst,subst_x,hd,turn,Cover.flip,P.as_sum,map_sum,map_sum,map_sum,
    map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hh : 2*((↑(4*e:ℕ):ℤ)-wt (flipDir 4) i).toNat + i 0 =
      7*e+((e:ℤ)-wt (mixed (-2) (-7)) i).toNat := by
    have hx := h.turnBound i hi
    have hy := h.fourBound i hi
    simp only [flipDir,wt_mixed] at hx hy ⊢
    omega
  rw [reindex_term,reindex_term,map_mul,map_mul,map_pow,map_pow,subst_x,subst_y,subst_C,
    map_mul,map_mul,map_pow,map_pow,subst_x,subst_y,subst_C,mul_pow,← pow_mul,
    ← mul_assoc (x K^_),← pow_add,hh,pow_add]
  ring

open Sixfold.Last (Test tail)
open Sixfold.Last.Test (axisT axisZ)

theorem Side.regular [CharZero K] (g : Side P e a t b c d) (ha : a ≠ 0) (he : 0 < e)
    (h : Test 2 a t b c d q U V L) :
    Bound (dir 1 1) (subst (x K) (motion t c (tail a t b c d)) (turn e (result a t b e P))) e := by
  have hg := g.region ha he
  obtain ⟨S,hS⟩ := h.out_eval g.cover g.reg
  change atPair (base K) (axisZ L t) (axisT U) (result a t b e P) = embed K S at hS
  have hu : axisT U ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero _ (sx_ne K)))
    ((map_ne_zero_iff _ (inj K)).mpr h.un)
  have hh : readAt (dir 2 2) (OneNinetySix.moved t c (tail a t b c d) (4*e) (result a t b e P)) U V =
      embed K (x K)^(-(↑(2*(4*e):ℕ):ℤ))*embed K (U^(4*e)*S) := by
    rw [readAt,dir_zero,dir_one,zpow_neg,show (2:ℤ) = ↑(2:ℕ) by rfl,zpow_natCast,
      OneNinetySix.moved,at_subst,at_x,at_flip hg.fourBound _ hu,OneNinetySix.argument h,hS,
      map_mul,map_pow,zpow_neg,zpow_natCast,axisT,mul_pow,inv_pow,← pow_mul,mul_assoc]
  have hb := probe_bound (by decide : dir 2 2 0 ≠ 0) (one_ne_zero : (1:K) ≠ 0) one_ne_zero
    (by rw [h.unit,map_one]) (by rw [h.linear,map_one,one_mul]) hh
  have hx := hb.subst (w := dir 1 1) ((bound_x _ _).pow 2) ((bound_x _ _).mul (bound_y _ _))
  rw [hg.pair] at hx
  intro i hi
  have hz := hx (idx (i 0+7*e) (i 1)) (by
    rw [mem_support_iff,← entry,entry_pad,entry,idx_eta,← mem_support_iff]
    exact hi)
  rw [wt_dir,idx_left,idx_right] at hz
  rw [wt_dir]
  omega

end J2.TripleSeven
