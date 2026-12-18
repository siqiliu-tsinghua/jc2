module

public import J2.Fourteen360.Quadratic

/-! # Transport of the final slope through the quadratic map -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Cluster
open Five357 (disc quad line push Pull)

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

private def delta (δ c : K) := (y K+C c)^2*linear δ - C (c^2)

private theorem difference (δ c : K) :
    Bound (inward 1 5) (delta δ c) (-1) ∧
    face (inward 1 5) (-1) (delta δ c) = C (2*c)*y K := by
  have hy := bound_y K (inward 1 5)
  have hs := ((bound_x K (inward 1 5)).C_mul δ).mul (nonpos ((y K+C c)^2) 1 5)
  have hb : Bound (inward 1 5) (y K^2-C δ*x K*(y K+C c)^2) (-2) :=
    ((hy.pow _).mono (by decide)).sub (hs.mono (by decide))
  rw [show delta δ c = C (2*c)*y K + (y K^2-C δ*x K*(y K+C c)^2) by
    simp [delta,linear, map_ofNat]; ring]
  refine ⟨(hy.C_mul _).add (hb.mono (by decide)),?_⟩
  rw [map_add,hb.face_zero (by decide),add_zero,face_C_mul]
  exact congrArg (C (2*c) * ·) (isWeightedHomogeneous_X K (inward 1 5) 1).weightedHomogeneousComponent_same

private theorem reflect [CharZero K] (hc : c ≠ 0) {r : ℤ}
    (h : Bound (inward 1 5) (subst (x K) (delta δ c) N) r) :
    Bound (inward 1 5) N r := by
  by_cases hz : N = 0
  · rw [hz]; exact bound_zero _ _
  obtain ⟨q,hq⟩ := top_exists (inward 1 5) hz
  obtain ⟨hb,hf⟩ := difference δ c
  have htop : Top (inward 1 5) (subst (x K) (delta δ c) N) q := by
    refine ⟨hq.bound.subst (bound_x _ _) hb,?_⟩
    rw [hq.bound.face_subst (bound_x _ _) hb,
      show face (inward 1 5) _ (x K) = x K from
        (isWeightedHomogeneous_X K _ _).weightedHomogeneousComponent_same,
      show inward 1 5 1 = -1 from rfl,hf]
    intro he
    have ht := congrArg (subst (x K) (C ((2*c)⁻¹)*y K)) he
    rw [subst_subst,subst_x,map_mul,subst_C,subst_y,← mul_assoc,← map_mul,
      mul_inv_cancel₀ (mul_ne_zero (by norm_num) hc),map_one,one_mul,subst_id,map_zero] at ht
    exact hq.ne ht
  exact hq.bound.mono (htop.le h)

private theorem side (P : Plane K) (c : K) :
    border (subst (x K*(y K+C c)) (y K) P) = border P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j ih =>
    have hj : j = 0 ∨ j = 1 := by omega
    rw [map_mul,map_mul,ih,map_mul]
    rcases hj with rfl|rfl
    · change _ * border (subst _ _ (x K)) = _ * border (x K)
      simp
    · change _ * border (subst _ _ (y K)) = _ * border (y K)
      simp

theorem Inverted.edge [CharZero K] (h : Inverted n P δ A) (hc : c ≠ 0)
    (he : Starts (center c (focus 1 2 (14*n) P)) (7*n))
    (ht : Bound (inward 1 5) (center c (focus 1 2 (14*n) P)) (-↑(7*n:ℕ))) :
    let W := center (c^2) (reciprocal n (output n A))
    border W ≠ 0 ∧ Bound (inward 1 5) W (-↑(7*n:ℕ)) := by
  have hd : subst (x K) (delta δ c) (center (c^2) (reciprocal n (output n A))) =
      linear δ^n*subst (x K*(y K+C c)) (y K) (center c (focus 1 2 (14*n) P)) := by
    have hp := congrArg (center c) h.child
    have hl : center c (linear δ) = linear δ := by simp [center,linear]
    rw [map_mul,map_pow,hl] at hp
    simpa only [cross,shear,center,delta,subst_subst,subst_x,subst_y,map_mul,map_pow,map_add,
      subst_C,sub_add_cancel,show subst (x K) (y K+C c) (linear δ) = linear δ from hl] using hp
  constructor
  · intro hz
    have hp := congrArg border hd
    rw [border_subst,hz,Polynomial.zero_comp,map_mul,side,map_pow,
      show border (linear δ) = 1 by simp [linear],one_pow,one_mul] at hp
    exact he.ne hp.symm
  · apply reflect (δ := δ) hc
    rw [hd]
    exact ((nonpos _ 1 5).mul (ht.subst
      (((bound_x K (inward 1 5)).mul (nonpos (y K+C c) 1 5)).mono (by decide))
      (bound_y _ _))).mono (by omega)

end J2.Fourteen360
