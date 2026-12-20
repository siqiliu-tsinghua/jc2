module

public import J2.FourHundred.FifteenThreeOuterShift
public import J2.FourHundred.FifteenThreePole

/-! # Evaluating the two inverse changes along the outer arc -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open TwoRoots

variable {F : Type*} [Field F]

theorem at_index_zero {w : Weight} {d : ℤ} (h : Bound w P d)
    (φ : K →+* F) {A : F} (ha : A ≠ 0) (B : F) :
    atPair φ A B (reindex w d 0 P) =
      A^d * atPair φ (A^(-w 0)*B) (A^(-w 1)) P := by
  rw [P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have he : A^(d-wt w s).toNat = A^d*((A^(-w 0))^(s 0)*(A^(-w 1))^(s 1)) := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (h s hs)),
      ← zpow_natCast _ (s 0),← zpow_natCast _ (s 1),← zpow_mul,← zpow_mul,
      ← zpow_add₀ ha,← zpow_add₀ ha]
    congr 1
    rw [wt_pair]
    ring
  rw [reindex_term,monomial_pair,map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,
    map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,mul_pow,he]
  ring

theorem eval_exchange (h : Limits R m) (φ : K →+* F) {A : F} (ha : A ≠ 0) (B : F) :
    atPair φ A B (exchange m R) = A^m*atPair φ (B/A^2) A R := by
  rw [exchange,at_index_zero h.inverse φ ha,dir_zero,dir_one,zpow_natCast,neg_neg,zpow_one]
  norm_num [zpow_neg,div_eq_inv_mul]

theorem eval_reverse (h : Panel P m f L) (e : Reversed P R m g)
    (φ : K →+* F) (A B : F) {T : F} (ht : T ≠ 0)
    (he : atPair φ A B (parameter g) = T) :
    A^(20*m)*atPair φ A B R = T^(20*m)*atPair φ (A/T) T⁻¹ P := by
  have hv := congrArg (atPair φ A B) e
  rw [at_subst,at_x,he,map_mul,map_pow,at_x] at hv
  rw [← hv]
  change atPair φ A T (subst (y K) (x K) (reindex ordinary ↑(20*m:ℕ) 0 P)) = _
  rw [at_subst,at_y,at_x,at_index_zero h.total φ ht,zpow_natCast]
  simp [ordinary,div_eq_inv_mul]

theorem zoom_slow (f : K[X]) : zoom 11 5 (along f) = slow f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial i c => simp [← C_mul_X_pow_eq_monomial,zoom]

theorem Panel.deep_outer (h : Panel P m f L) :
    x K^(397*m) ∣ subst (x K^20) (x K^25*outerArc L) P := by
  have ht := congrArg (zoom 11 5) (congrArg (translateY L) (Axis.zoom_row h.slope))
  have he : zoom 11 5 (translateY L (zoom 5 4 P)) =
      subst (x K^20) (x K^25*outerArc L) P := by
    change zoom 11 5 (translateY L (subst (x K^4) (x K^5*y K) P)) = _
    rw [translateY,subst_subst,map_pow,subst_x,map_mul,map_pow,subst_x,subst_y]
    change subst (x K^5) (x K^11*y K) _ = _
    rw [subst_subst,map_pow,subst_x,map_mul,map_pow,subst_x,map_add,subst_y,
      ← pow_mul,← pow_mul,add_comm]
    have hw := zoom_slow L
    unfold zoom at hw
    rw [hw]
    rfl
  rw [he,map_mul,map_pow,map_mul,map_pow,zoom_eq h.outer] at ht
  have hz : translateY L (x K) = x K := subst_x _ _
  have hz' : zoom 11 5 (x K) = x K^5 := subst_x _ _
  rw [hz,hz',← pow_mul,← mul_assoc,← pow_add,show 5*(5*(15*m))+22*m = 397*m by omega] at ht
  exact ⟨_,ht⟩

end J2.FourHundred.FifteenThree
