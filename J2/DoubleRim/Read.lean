module

public import J2.DoubleRim.Upper
public import J2.FourClusters.Lift
public import J2.Coefficients.Cone

/-! # Reading a linear remainder on two distinct formal branches -/

@[expose] public section
noncomputable section
namespace J2.DoubleRim
open Polynomial

variable {K : Type*} [Field K] {P Q R S H T : Plane K}
    {a b c d e t l u v w z p q r J : K} {m n i j k : ℕ} {f g : K[X]}
open FourClusters (atCurve atCurve_x atCurve_y atCurve_C atCurve_border at_zero lift_at)
open GD (Agree)
open Residue

def tangent (z u : K) := C z+C u*X

theorem lifts (hb : b ≠ 0) (u v : K) :
    ∃ f g : K[X], Agree 2 f (tangent 0 u) ∧ Agree 2 g (tangent b v) ∧
      X^36 ∣ atCurve f (curve b u v) ∧ X^36 ∣ atCurve g (curve b u v) := by
  obtain ⟨f,hf,hd⟩ := lift_at (U := curve b u v) (f := tangent 0 u)
    (by decide : 0 < 2) (m := 36) (by refine ⟨-C u*C v,?_⟩;simp [curve,tangent];ring)
    (by simp [curve,x,y,FourClusters.atCurve,tangent,hb]) (by decide)
  obtain ⟨g,hg,he⟩ := lift_at (U := curve b u v) (f := tangent b v)
    (by decide : 0 < 2) (m := 36) (by refine ⟨-C u*C v,?_⟩;simp [curve,tangent];ring)
    (by simp [curve,x,y,FourClusters.atCurve,tangent,hb]) (by decide)
  exact ⟨_,_,hf,hg,hd,he⟩

theorem unpad (h : Rim n (x K^k*P) d) (he : n = k+m) : Rim m P d := by
  refine ⟨h.width.unpad_x.mono (by omega),?_,fun hd => (h.same hd).unpad_dir.mono (by omega)⟩
  have ht := h.other
  rw [map_mul,map_pow,show tilt d (x K) = x K by simp [tilt]] at ht
  exact ht.unpad_x.mono (by omega)

theorem low_linear (h : Low P 2) :
    P = along (slice P 1)*y K+along (slice P 0) := by
  apply slice_ext
  intro j
  rw [slice_add,slice_along_mul,slice_along]
  have hy : slice (y K) j = if 1 = j then 1 else 0 := by simpa using slice_y_pow (K := K) 1 j
  rw [hy]
  rcases j with _|_|j
  · simp
  · simp
  · rw [(low_iff.mp h) _ (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    ring

theorem low_degree (h : Rim m P d) : (slice P 0).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [slice_coeff]
  by_contra he
  have hh := h.width _ (MvPolynomial.mem_support_iff.mpr he)
  rw [wt_axis,idx_left] at hh
  omega

theorem constant (h : Rim 0 P d) : ∃ a, P = MvPolynomial.C a := by
  have h₁ : slice P 1 = 0 := h.vertical_degree.slice_zero (by decide)
  rw [low_linear (h.vertical_degree.mono (by decide)),h₁,map_zero,zero_mul,zero_add,
    eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (low_degree h)),along_C]
  exact ⟨_,rfl⟩

theorem plane (h : Rim 1 P d) (hh : Low P 2) : ∃ a l c, P = affine a l c := by
  have h₁ := h.slice_le (show Bound (axis 1) P (↑(1:ℕ)) from hh) (i := 0) (by decide)
  refine ⟨(slice P 1).coeff 0,(slice P 0).coeff 0,(slice P 0).coeff 1,?_⟩
  refine (low_linear hh).trans ?_
  conv_lhs => rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h₁),
    eq_X_add_C_of_natDegree_le_one (low_degree h),map_add,map_mul,along_C,along_C,along_C,along_X]
  unfold affine
  ring

theorem interpolate (h : Low P 2) (h₀ : f.eval 0 = 0) (h₁ : g.eval 0 ≠ 0)
    (hf : X^n ∣ atCurve f P) (hg : X^n ∣ atCurve g P) : x K^n ∣ P := by
  apply FourClusters.interpolate_at (k := 1) (η := ![f,g]) _ h
  · intro i; fin_cases i
    · exact hf
    exact hg
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h₀,h₁,Ne.symm h₁]

end J2.DoubleRim
