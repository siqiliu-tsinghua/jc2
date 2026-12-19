module

public import J2.ThreeEightyFour.AtlasOrderFour
import J2.Approx.Unit

/-! # Divisibility of every square error through the eighth order -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

variable {g : K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem recast_axis {E : ℤ} (P : Plane K) :
    Bound (inward 4 1) (recast m E P) (-E) := by
  intro d hd
  obtain ⟨u,hu,rfl⟩ := reindex_hit hd
  rw [wt_inward,idx_left,idx_right,wt_dir]
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem disk_row (h : PowerRow 2 U i g) :
    PowerRow 2 (onDisk U) i (X^i*expand K 4 g) := by
  obtain ⟨S,T,he,ht⟩ := h.repr
  have hn := (expand_ne_zero (by decide : 0 < 4)).mpr h.nz
  refine ⟨h.pos,mul_ne_zero (pow_ne_zero _ X_ne_zero) hn,onDisk S,y K^i*onDisk T,?_,?_⟩
  · rw [onDisk,onDisk,onDisk,← map_pow,← map_sub,he,map_mul,map_pow,subst_x,mul_pow,mul_assoc]
  · rw [map_mul,map_pow,border_y,disk_border,ht]

omit [IsAlgClosed K] in
theorem disk_order (hg : g ≠ 0) (hz : z ≠ 0) (i : ℕ) :
    (X^i*expand K 4 g).rootMultiplicity z = g.rootMultiplicity (z^4) := by
  have hn := (expand_ne_zero (by decide : 0 < 4)).mpr hg
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hn),
    rootMultiplicity_eq_zero (by simp [hz]),zero_add,expand_eq_comp_X_pow,
    order_comp_pow hg hz (by decide)]

omit [CharZero K] [IsAlgClosed K] in
theorem origin_four (hb : border U = (X^2*L)^2) (hn : L.eval 0 ≠ 0) : Starts U 4 := by
  have hL : L ≠ 0 := fun h => hn (by rw [h,eval_zero])
  have he := mul_ne_zero (pow_ne_zero 2 (X_ne_zero (R := K))) hL
  refine ⟨hb.trans_ne (pow_ne_zero 2 he),?_⟩
  rw [hb,← row_order_zero,order_pow he,rootMultiplicity_mul he,row_order_zero,
    natTrailingDegree_X_pow,rootMultiplicity_eq_zero hn]

theorem Stage.nine_orders (h : Stage P Q f L J [4,2]) (p : Places f L z v)
    (ho : onDisk R = y K^16*P) (hR : Bound (inward 4 1) R (-16))
    (hb : border R = (X^2*L)^2) (hu : (border U).natDegree = 4)
    (hd : x K^4 ∣ focus 1 1 8 (center z P)-U^2)
    (hr : PowerRow 2 R i g) (hi : i ≤ 8) : X^2*L ∣ g := by
  have hs := disk_row hr
  rw [ho] at hs
  have h₁ := h.order_four p hu hd hs hi
  have h₂ := h.order_two p hs hi
  rw [disk_order hr.nz p.zn] at h₁
  rw [disk_order hr.nz p.vn] at h₂
  have h₀ : 2 ≤ g.rootMultiplicity 0 := by
    rw [row_order_zero]
    have hh := hr.initial_order (a := 4) (b := 1) (by decide) (by decide : 0 < 2)
      (origin_four hb h.orbit.nz) hR (by decide)
    omega
  have hc := coprime_linear (z := 0) (v := L) h.orbit.nz
  rw [map_zero,sub_zero] at hc
  apply hc.pow_left.mul_dvd
  · have hz := (pow_dvd_pow (X-C (0:K)) h₀).trans (pow_rootMultiplicity_dvd g 0)
    simpa using hz
  · have he := isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr p.diff))
    rw [p.shape]
    exact he.pow.mul_dvd ((pow_dvd_pow _ h₁).trans (pow_rootMultiplicity_dvd g _))
      ((pow_dvd_pow _ h₂).trans (pow_rootMultiplicity_dvd g _))

end J2.ThreeEightyFour.Atlas
