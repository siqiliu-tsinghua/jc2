module

public import J2.Poles.Column

/-! # Two double roots: the first column prevents cancellation -/

@[expose] public section
noncomputable section
namespace J2.OneTwentyFive
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {z w : K} {f S : Polynomial K}

theorem pair (h : Clock 4 5 f S 1) (hd : f.natDegree = 5)
    (h₀ : f.rootMultiplicity 0 = 1) (hz : f.rootMultiplicity z = 2)
    (hw : f.rootMultiplicity w = 2) (hn : z ≠ w) :
    z^2+w^2 ≠ 0 := by
  have z₀ : z ≠ 0 := fun e => by rw [e,h₀] at hz; contradiction
  have w₀ : w ≠ 0 := fun e => by rw [e,h₀] at hw; contradiction
  obtain ⟨r₀,e₀⟩ := h.at_root ((rootMultiplicity_pos h.nz).mp (show 0 < f.rootMultiplicity 0 by omega))
  obtain ⟨rz,ez⟩ := h.at_root ((rootMultiplicity_pos h.nz).mp (show 0 < f.rootMultiplicity z by omega))
  obtain ⟨rw',ew⟩ := h.at_root ((rootMultiplicity_pos h.nz).mp (show 0 < f.rootMultiplicity w by omega))
  rw [h₀] at e₀
  rw [hz] at ez
  rw [hw] at ew
  have hs : S.natDegree ≤ 4 := by
    by_contra! ht
    have := h.degree (by omega) (by omega)
    omega
  obtain ⟨A,hA⟩ := dvd_iff_isRoot.mpr r₀
  rw [map_zero,sub_zero] at hA
  rw [IsRoot,hA,eval_mul,eval_X] at rz
  obtain ⟨B,hB⟩ := dvd_iff_isRoot.mpr (show A.IsRoot z from (mul_eq_zero.mp rz).resolve_left z₀)
  rw [IsRoot,hA,hB,eval_mul,eval_mul,eval_X,eval_sub,eval_X,eval_C] at rw'
  obtain ⟨L,hL⟩ := dvd_iff_isRoot.mpr (show B.IsRoot w from
    (mul_eq_zero.mp ((mul_eq_zero.mp rw').resolve_left w₀)).resolve_left (sub_ne_zero.mpr hn.symm))
  have hS : S = X*(X-C z)*(X-C w)*L := by rw [hA,hB,hL]; ring
  have hx := mul_ne_zero (mul_ne_zero X_ne_zero (X_sub_C_ne_zero z)) (X_sub_C_ne_zero w)
  have hln : L ≠ 0 := fun e => h.nonzero (by rw [hS,e,mul_zero])
  rw [hS,natDegree_mul hx hln,
    natDegree_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero z)) (X_sub_C_ne_zero w),
    natDegree_mul X_ne_zero (X_sub_C_ne_zero z),natDegree_X,natDegree_X_sub_C,natDegree_X_sub_C] at hs
  rw [eq_X_add_C_of_natDegree_le_one (by omega : L.natDegree ≤ 1)] at hS
  simp only [hS,derivative_mul,derivative_X_sub_C,derivative_X,eval_mul,eval_add,
    eval_sub,eval_X,eval_C,eval_one] at e₀ ez ew
  norm_num at e₀ ez ew
  intro hc
  apply mul_ne_zero (by norm_num : (3:K) ≠ 0) (pow_ne_zero 2 (sub_ne_zero.mpr hn))
  linear_combination w^2*ez + z^2*ew - 3*(z-w)^2*e₀ + hc

end J2.OneTwentyFive
