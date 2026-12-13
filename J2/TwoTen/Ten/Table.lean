module

public import J2.TwoTen.Ten.Scale

/-! # The polynomial source on the final table -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {δ J B c a m z : K}

def source (J δ c a m : K) : Plane K :=
  C J*near c a m*((1+x K)*near c a m+C δ*x K)

theorem reindex_last (P : Plane K) :
    reindex (inward 3 1) (-45) 1 (x K^46*P) =
      x K*subst (x K) (x K^3*y K) P := by
  have hx : Bound (inward 3 1) (x K^46) (-45) := ((bound_x K _).pow 46).mono (by decide)
  have ht : reindex (inward 3 1) (-45) 1 (x K^46) = x K := by
    simpa using reindex_xy (inward 3 1) (-45) 46 0 (1:K)
  rw [show (-45:ℤ) = -45+0 by decide,hx.reindex_mul (nonpos P 3 1),ht]
  exact congrArg (x K * ·) (reindex_unscaled 3 P)

theorem table_jac (hp : LowSide 18 1 c a m P) (hq : LowSide 30 1 c a m Q)
    (hj : localJac 18 30 (atZ 18 1 P) (atZ 30 1 Q) = x K^46*rhs (-J) δ 1) :
    jac (tableOf 18 1 c a m P) (tableOf 30 1 c a m Q) = source J δ c a m := by
  have ht := reindex_inward hp hq 18 30
  have h₁ : pderiv 1 (shift c a m) = 1 := by simp [shift,x,y]
  norm_num only [one_mul,Int.cast_one,translated,localJac_subst_y,h₁,mul_one,hj,map_mul (subst _ _),
    map_pow (subst _ _),subst_x] at ht
  change localJac 0 0 (tableOf 18 1 c a m P) (tableOf 30 1 c a m Q) =
    reindex (inward 3 1) (-45) 1 (x K^46*subst (x K) (shift c a m) (rhs (-J) δ 1)) at ht
  rw [local_zero,reindex_last,subst_subst,subst_x] at ht
  have h₂ : subst (x K) (x K^3*y K) (shift c a m) = near c a m := by
    simp only [near,shift,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
    ring
  rw [h₂] at ht
  apply mul_left_cancel₀ (neg_ne_zero.mpr (show x K ≠ 0 from X_ne_zero _))
  rw [ht,source,rhs]
  simp only [map_mul,map_add,map_neg,map_one,subst_x,subst_y,subst_C]
  ring

structure Sheet (s : ℕ) (δ z c a m : K) (U : Plane K) : Prop where
  width : Bound (axis 0) U s
  height : Bound (axis 1) U ↑(2*s)
  top : slice U (2*s) = (Polynomial.C (z^2)*(1+Polynomial.X))^s
  origin : ∃ P, Box P (6*s) (2*s) δ ∧ U = tableOf (6*s) 1 c a m (chart (6*s) δ P) ∧
    LowSide (6*s) 1 c a m (chart (6*s) δ P) ∧ Upper s 1 z (chart (6*s) δ P)

theorem Ready.sheet [CharZero K] {s : ℕ} (h : Ready s δ z 1 P) (hz : z ≠ 0)
    (hl : LowSide (6*s) 1 c a m (chart (6*s) δ P)) :
    Sheet s δ z c a m (tableOf (6*s) 1 c a m (chart (6*s) δ P)) :=
  ⟨h.upper.width hl,h.upper.high c a m,by simpa using h.upper.row hz hl,_,h.box,rfl,hl,h.upper⟩

theorem sheets [CharZero K] [IsAlgClosed K] {R : Plane K}
    (g : Input P Q R z J) (hz : z ≠ 0) :
    ∃ U V δ κ a m, Sheet 3 δ z (-z)⁻¹ a m U ∧ Sheet 5 δ z (-z)⁻¹ a m V ∧ κ ≠ 0 ∧
      jac U V = source κ δ (-z)⁻¹ a m := by
  obtain ⟨U,V,δ,κ,hp,hq,hκ,hj⟩ := prepare g hz
  have ht := chart_jac hp.box hq.box (J := -κ) (by rw [neg_neg]; exact hj)
  have hs := atZ_jac hp.box.large hq.box.large ht 1
  obtain ⟨a,m,hl,hr⟩ := light (neg_ne_zero.mpr hκ) (inv_ne_zero (neg_ne_zero.mpr hz))
    (hp.light hz) (hq.light hz) hs
  exact ⟨_,_,_,_,_,_,hp.sheet hz hl,hq.sheet hz hr,hκ,table_jac hl hr hs⟩

end J2.TwoTen.Ten
