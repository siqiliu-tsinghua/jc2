module

public import J2.Pivot.Arc
public import J2.Light.Pair

/-! # Critical product in an integral light chart of unit Jacobian -/

@[expose] public section
noncomputable section
namespace J2.Pivot.Point
open Polynomial Residue

variable {K L : Type*} [Field K] [Field L] {i : ℕ} {z : K} {p : K[X]}
    {P Q : Plane K}

variable {J : K} {E F k a c j : ℕ}

variable [CharZero K] [IsAlgClosed K] [IsAlgClosed L] (h : Point K L)

/-- A light root which reaches the ordinary Jacobian with exponent zero. -/
theorem light (ht : (border P).rootMultiplicity z = k) (hk : 1 < k)
    (he : E = a*k) (hf : F = a+j) (hc : a = c+1)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^(E+F-c)) (hn : J ≠ 0)
    (test : GD.lightTest E c k = false) :
    h.AtMost (j*(k-1)) (h.single 1 P Q z) := by
  have hp : Starts (center z P) k := row_center_starts
    (by intro hz; rw [hz,rootMultiplicity_zero] at ht; omega) ht
  obtain ⟨p,hz,hu,hv⟩ := Light.unit_arc (E := E) (F := F) (c := c) hp (by omega)
    he (by omega) (hj.trans (mul_comm _ _)) (by simpa using hn) test
  let t := subst (x K) (y K+along p)
  have ha : 0 < a := by omega
  have hs : (border (t P)).rootMultiplicity 0 = k := by
    rw [show t = _ from rfl,border_subst,map_add,border_along,hz]
    simp only [border_y]
    rw [order_comp (by intro hz; rw [hz,rootMultiplicity_zero] at ht; omega) (by simp),
      eval_add,eval_X,eval_C,zero_add,ht]
  have h₁ : Bound (inward a 1) (center 0 (t P)) (-(E:ℤ)) := by
    simpa [center] using (show Bound (inward a 1) (t P) (-(E:ℤ)) from hu)
  have h₂ : Bound (inward a 1) (center 0 (t Q)) (-(F:ℤ)) := by
    simpa [center] using (show Bound (inward a 1) (t Q) (-(F:ℤ)) from hv)
  have h₃ : localJac E F (t P) (t Q) = MvPolynomial.C J*x K^(E+F-c) := by
    rw [show t = _ from rfl,localJac_subst_y,hj]
    simp [along_dy,y]
  have h₄ := move_source (b := 1) (m := E) (n := F) h₁ h₂ h₃ (E' := 0) (D' := 0)
    (j := 1) (by simp) (by simp) (by
      have hh := Nat.le_mul_of_pos_right a (show 0 < k by omega)
      omega)
  have h₅ := Pivot.ordinary (n := 0) h₄
  rw [h.single_arc (by decide) hz]
  simpa only [one_mul] using h.terminal (i := 1) (a := a) (b := 1) (m := E) (n := F)
    (j := j) (by decide) ha (by decide) h₁ h₂ hs hk he.symm hf.symm
    (h.separate_jac (by decide : 0 < 1) h₅ (by simpa using hn))

end J2.Pivot.Point
