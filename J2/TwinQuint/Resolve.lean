module

public import J2.TwinQuint.Transport

/-! # Resolving both resonant polynomial motions by their leading degrees -/

@[expose] public section
noncomputable section
namespace J2.TwinQuint
open Polynomial Residue IntegralAxis IntegralTwo

variable {K : Type*} [Field K] [CharZero K] {P Q H₀ : Plane K}
    {A B F G H I N U V T W R S L M : K[X]} {a b c d e u s v w j h z J : K} {i n m : ℕ}

local notation "D" => derivative

omit [CharZero K] in
theorem affine_deg (s u : K) : (affine s u).natDegree ≤ 1 := by
  apply (natDegree_add_le ..).trans
  exact max_le ((natDegree_C_mul_le ..).trans natDegree_X.le) (by simp)

omit [CharZero K] in
private theorem solve3 (hj : j ≠ 0) (ha : br 2 5 A B = C j)
    (hv : variation3 A B F G = C j*T) :
    ∃ W, 4*F = 2*A*T-br 2 4 A W := by
  let W := C j⁻¹*(2*A*G-5*B*F)
  have hw : C j*W = 2*A*G-5*B*F := by
    unfold W
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hj,map_one,one_mul]
  refine ⟨W,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr hj)
  rw [mul_sub,← br_scale,hw,mul_left_comm (C j),mul_left_comm (C j) (2*A),← hv,← ha]
  norm_num [variation3,br,derivative_mul,map_ofNat]
  ring

private theorem resolve (ha : A.natDegree = 10) (hu : T.natDegree ≤ 1) (hf : F.natDegree ≤ 10)
    (hm : 0 < m) (hr : R.natDegree = m*5) (he : (br 2 m A R).natDegree ≤ 11)
    (hc : (m:K[X])*F = 2*A*T-br 2 m A W) :
    ∃ (a : K) (U : K[X]), U.natDegree ≤ 2 ∧ W = U+C a*R := by
  obtain ⟨a,hd⟩ := remove_top hr (by omega) W
  refine ⟨a,_,?_,(sub_add_cancel W (C a*R)).symm⟩
  have hw : (br 2 m A W).natDegree ≤ 11 := by
    rw [show br 2 m A W = 2*A*T-(m:K[X])*F by rw [hc];ring]
    refine (natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans ?_) ?_)
    · have hh : (2*A).natDegree ≤ 10 := by
        rw [← map_ofNat C]
        exact (natDegree_C_mul_le ..).trans ha.le
      omega
    · rw [← map_natCast C]
      exact (natDegree_C_mul_le ..).trans (by omega)
  have ht := (natDegree_sub_le _ _).trans (max_le hw ((natDegree_C_mul_le a _).trans he))
  rw [← br_sub] at ht
  by_contra! h
  have hh := br_degree (i := 2) (l := m)
    (ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega))
    (ne_zero_of_natDegree_gt h) (by rw [ha];omega)
  omega

theorem resolve2 (ha : A.natDegree = 10) (hb : B.natDegree = 25) (hj : j ≠ 0)
    (h : br 2 5 A B = C j) (hf : F.natDegree ≤ 10) (hu : U.natDegree ≤ 1)
    (hv : vari 2 A B F G = 2*C j*U) :
    ∃ (R : K[X]) (d : K), R.natDegree ≤ 2 ∧ 5*F = 4*A*U-2*br 2 5 A R+C d := by
  rw [mul_assoc,mul_left_comm] at hv
  obtain ⟨W,hw,_⟩ := solve (m := 5) (by decide : 2 ≤ 2) rfl hj h hv
  have hu' : (2*U).natDegree ≤ 1 := by rw [← map_ofNat C];exact (natDegree_C_mul_le ..).trans hu
  obtain ⟨a,T,ht,rfl⟩ := resolve ha hu' hf (by decide) hb (by simp [h]) hw
  have hi : (2:K[X])*C (2:K)⁻¹ = 1 := by
    rw [← map_ofNat C,← map_mul,mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0),map_one]
  refine ⟨C (2:K)⁻¹*T,-(a*j),(natDegree_C_mul_le ..).trans ht,?_⟩
  rw [br_scale,map_neg,map_mul C a j,← h]
  norm_num [br,derivative_mul,map_ofNat] at hw hi ⊢
  linear_combination hw+(2*A*D T-5*D A*T)*hi

theorem resolve3 (ha : A.natDegree = 10) (hj : j ≠ 0)
    (h : br 2 5 A B = C j) (hf : F.natDegree ≤ 10) (hu : U.natDegree ≤ 1)
    (hv : variation3 A B F G = 6*C j*U) :
    ∃ S : K[X], S.natDegree ≤ 2 ∧ 4*F = 12*A*U-6*br 2 4 A S := by
  rw [mul_assoc,mul_left_comm] at hv
  obtain ⟨W,hw⟩ := solve3 hj h hv
  have hu' : (6*U).natDegree ≤ 1 := by rw [← map_ofNat C];exact (natDegree_C_mul_le ..).trans hu
  have he : br 2 4 A (A^2) = 0 := by norm_num [br,derivative_pow,map_ofNat];ring
  obtain ⟨a,T,ht,rfl⟩ := resolve (m := 4) ha hu' hf (by decide) (R := A^2)
    (by rw [natDegree_pow,ha]) (by simp [he]) (by norm_num;exact hw)
  have hi : (6:K[X])*C (6:K)⁻¹ = 1 := by
    rw [← map_ofNat C,← map_mul,mul_inv_cancel₀ (by norm_num : (6:K) ≠ 0),map_one]
  refine ⟨C (6:K)⁻¹*T,(natDegree_C_mul_le ..).trans ht,?_⟩
  rw [br_scale]
  norm_num [br,derivative_mul,map_ofNat,derivative_pow] at hw hi ⊢
  linear_combination hw+(2*A*D T-4*D A*T)*hi

end J2.TwinQuint
