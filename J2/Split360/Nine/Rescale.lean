module

public import J2.Split360.Nine.Flux

/-! # Clearing the sixth root on the horizontal face -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem Normalized.warped (h : Normalized P b u F) (hp : Bound (axis 1) P ↑(36:ℕ)) :
    warp (pair b^3) X (topY 36 (MvPolynomial.C u*P))=vertical (pair b)^90*topY 36 F := by
  apply plane_ext
  intro i
  rw [coeff_warp,comp_X,← map_pow,coeffX_vertical_mul]
  rcases le_or_gt i 36 with hi|hi
  · let j := 36-i
    have he : i+j=36 := by dsimp only [j];omega
    rw [topRow (hp.C_mul u) he,topRow h.monic.bound he]
    have ht := congrArg (fun T => slice T j) h.same
    rw [slice_scaleY,slice_along_mul] at ht
    apply mul_left_cancel₀ (pow_ne_zero 18 (pair_ne b))
    rw [mul_left_comm,← ht,← mul_assoc,← pow_add,he,← pow_mul,← mul_assoc,← pow_add]
  rw [top_high _ hi,top_high _ hi,mul_zero,mul_zero]

theorem power_match [CharZero K] (hm : 0<m) (hf : f ≠ 0)
    (hp : border P=f) (hq : border Q=f) (h : x K^n ∣ P^m-Q^m) :
    x K^n ∣ P-Q := by
  rw [← geom_sum₂_mul] at h
  apply x_pow_cancel _ h
  rw [map_sum]
  simp only [map_mul,map_pow,hp,hq]
  rw [geom_sum₂_self]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ hf)

theorem rescaled [CharZero K] (h : MonicY F 36) (hf : f ≠ 0) (hk : 90 ≤ k)
    (hw : border W=f^k) (hp : warp (f^3) X P=vertical f^90*topY 36 F)
    (hd : x K^128 ∣ W^6-vertical f^(6*k-90)*P) :
    f^21*coeffX W 7=f^k*term 6 36 F 7 := by
  have hx := map_dvd (warp (f^3) X) hd
  rw [map_pow,show warp (f^3) X (x K) = x K*vertical (f^3) from subst_x ..,
    mul_pow,map_sub,map_pow (warp _ _),map_mul,map_pow (warp _ _),warp_vertical,comp_X,hp,← mul_assoc,
    ← pow_add,Nat.sub_add_cancel (by omega : 90≤6*k)] at hx
  have hy := (pow_dvd_pow (x K) (by decide : 18≤128)).trans ((dvd_mul_right ..).trans hx)
  have hz := dvd_add hy ((root_pow (by decide : 0<6) (top_border h) 18).mul_left
    (vertical f^(6*k)))
  rw [mul_sub,sub_add_sub_cancel,Nat.mul_comm 6 k,pow_mul,← map_pow vertical f,← mul_pow] at hz
  have ha : border (warp (f^3) X W)=f^k := by
    rw [← coeffX_zero,coeff_warp,coeffX_zero,hw,comp_X,pow_zero,one_mul]
  have hb : border (vertical (f^k)*root 6 (topY 36 F) 18)=f^k := by
    rw [map_mul,border_vertical,root_border (top_border h),mul_one]
  have hg := coeffX_eq (power_match (by decide : 0<6) (pow_ne_zero k hf) ha hb hz)
    (by decide : 7<18)
  rw [coeff_warp,comp_X,← pow_mul,coeffX_vertical_mul] at hg
  exact hg

end J2.Split360.Nine
