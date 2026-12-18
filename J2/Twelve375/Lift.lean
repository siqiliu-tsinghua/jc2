module

public import J2.Twelve375.Raw

/-! # Detecting the nonzero branch after the degree-five change of variables -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}

theorem detect {w : Weight} {M : ℤ} (hu : Bound w (U-C a*x K) (w 0-1))
    (hv : Bound w (V-C b*y K) (w 1-1)) (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : Bound w (subst U V P) M) : Bound w P M := by
  by_cases he : P = 0
  · rw [he]; exact bound_zero _ _
  obtain ⟨r,hr⟩ := top_exists w he
  have hU : Bound w U (w 0) := by
    simpa using (hu.mono (by omega : w 0-1 ≤ w 0)).add ((bound_x K w).C_mul a)
  have hV : Bound w V (w 1) := by
    simpa using (hv.mono (by omega : w 1-1 ≤ w 1)).add ((bound_y K w).C_mul b)
  apply hr.bound.mono
  by_contra! hlt
  have hw := hp.face_zero hlt
  have hx := hu.face_zero (by omega : w 0-1 < w 0)
  have hy := hv.face_zero (by omega : w 1-1 < w 1)
  rw [map_sub,sub_eq_zero,face_C_mul,show face w (w 0) (x K) = x K from
    (isWeightedHomogeneous_X K w 0).weightedHomogeneousComponent_same] at hx
  rw [map_sub,sub_eq_zero,face_C_mul,show face w (w 1) (y K) = y K from
    (isWeightedHomogeneous_X K w 1).weightedHomogeneousComponent_same] at hy
  rw [hr.bound.face_subst hU hV,hx,hy] at hw
  have h := congrArg (subst (C a⁻¹*x K) (C b⁻¹*y K)) hw
  rw [subst_subst,map_mul,subst_C,subst_x,map_mul,subst_C,subst_y,← mul_assoc,← mul_assoc,← map_mul,
    ← map_mul,mul_inv_cancel₀ ha,mul_inv_cancel₀ hb,map_one,one_mul,one_mul,subst_id,map_zero] at h
  exact hr.ne h

theorem Window.lifted [CharZero K] (h : Window P k z) (hz : z ≠ 0) :
    Bound (inward 2 3) (center (z^5) (raw k P)) (-↑(4*k:ℕ)) := by
  let M := y K + C z
  have hy := bound_y K (inward 2 3)
  have hx := bound_x K (inward 2 3)
  have hu : Bound (inward 2 3) (x K*M-C z*x K) (inward 2 3 0-1) := by
    rw [show x K*M-C z*x K = x K*y K by dsimp [M]; ring]
    exact (hx.mul hy).mono (by decide)
  have hv : Bound (inward 2 3) (M^5-C (z^5)-C (5*z^4)*y K) (inward 2 3 1-1) := by
    rw [show M^5-C (z^5)-C (5*z^4)*y K =
      y K^2*(y K^3+5*y K^2*C z+10*y K*C z^2+10*C z^3) by
      dsimp [M]; simp only [map_mul,map_pow,map_ofNat]; ring]
    exact ((hy.pow 2).mul (nonpos _ 2 3)).mono (by decide)
  apply detect hu hv hz (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))
  have he := congrArg (center z) h.cover
  unfold center at *
  rw [subst_subst,map_add,subst_y,subst_C,sub_add_cancel,subst_x]
  rw [subst_subst,map_mul,map_pow,subst_x,subst_y,map_mul,map_pow,subst_y] at he
  rw [he]
  exact ((nonpos _ 2 3).mul h.outer).mono (by omega)

namespace Jet
variable (t : Jet K)

theorem adjustment :
    Bound (inward 2 3) (y K+C t.a*x K^2+C t.b*x K^3+C t.c*x K^4+
      C t.d*x K^5+C t.e*x K^6) (inward 2 3 1) := by
  have hx := bound_x K (inward 2 3)
  refine (((((bound_y K _).add (((hx.pow 2).C_mul _).mono ?_)).add
    (((hx.pow 3).C_mul _).mono ?_)).add (((hx.pow 4).C_mul _).mono ?_)).add
    (((hx.pow 5).C_mul _).mono ?_)).add (((hx.pow 6).C_mul _).mono ?_) <;> decide

theorem shifted : Bound (inward 2 1) t.liftY (inward 2 1 1) := by
  have hx := bound_x K (inward 2 1)
  unfold liftY
  refine (((((bound_y K _).add (((hx.pow 2).C_mul _).mono ?_)).add
    (((hx.pow 3).C_mul _).mono ?_)).add (((hx.pow 4).C_mul _).mono ?_)).add
    (((hx.pow 5).C_mul _).mono ?_)).add (((hx.pow 6).C_mul _).mono ?_) <;> decide

theorem moved {z : K} (P : Plane K) (k : ℕ) :
    center z (t.flipped k P) = subst (x K) t.liftY (center z (raw k P)) := by
  simp only [center,flipped,raw,liftY,subst_subst,subst_x,map_add,map_mul,map_pow,subst_y,subst_C]
  congr 2
  ring

end Jet

theorem Window.adjusted [CharZero K] (h : Window P k z) (hz : z ≠ 0) (t : Jet K) :
    Bound (inward 2 3) (center (z^5) (t.flipped k P)) (-↑(4*k:ℕ)) := by
  rw [Jet.moved]
  exact (h.lifted hz).subst (bound_x K _) t.adjustment

end J2.Twelve375
