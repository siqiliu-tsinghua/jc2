module

public import J2.IntegralAxis.Degree

/-! # Cramer's identities and removal of the unique resonant degree -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m e : ℕ}

theorem br_sub (i l : ℕ) (A B F : Polynomial K) (a : K) :
    br i l A (B-C a*F) = br i l A B-C a*br i l A F := by
  simp only [br,map_sub,derivative_C_mul]
  ring

theorem br_scale (i l : ℕ) (A B : Polynomial K) (a : K) :
    br i l A (C a*B) = C a*br i l A B := by
  simp only [br,derivative_C_mul]
  ring

theorem cramer (hn : n ≤ 3) (hm : n+m = 7) (hj : j ≠ 0)
    (ha : br 3 4 A B = C j) (hv : variation n A B F G = C j*T) :
    ∃ W, (m:Polynomial K)*F = 3*A*T-br 3 m A W ∧
      (m:Polynomial K)*G = 4*B*T-br 4 m B W := by
  let W := C j⁻¹*(3*A*G-4*B*F)
  have hw : C j*W = 3*A*G-4*B*F := by
    unfold W
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hj,map_one,one_mul]
  have hm' : (m:Polynomial K) = 7-n := eq_sub_of_add_eq (by rw [add_comm,← Nat.cast_add,hm]; norm_num)
  have hj' := C_ne_zero.mpr hj
  refine ⟨W,?_,?_⟩
  · apply mul_left_cancel₀ hj'
    rw [mul_sub,← br_scale,hw,mul_left_comm (C j),mul_left_comm (C j) (3*A),← hv,← ha,hm']
    simp only [variation,br,hm',Nat.cast_sub hn,Nat.cast_sub (by omega : n ≤ 4),
      Nat.cast_ofNat,map_sub,derivative_mul,derivative_ofNat]
    ring
  apply mul_left_cancel₀ hj'
  rw [mul_sub,← br_scale,hw,mul_left_comm (C j),mul_left_comm (C j) (4*B),← hv,← ha,hm']
  simp only [variation,br,hm',Nat.cast_sub hn,Nat.cast_sub (by omega : n ≤ 4),
    Nat.cast_ofNat,map_sub,derivative_mul,derivative_ofNat]
  ring

theorem remove_top (hr : R.natDegree = n) (hn : 0 < n) (W : Polynomial K) :
    ∃ a : K, (W-C a*R).natDegree ≠ n := by
  by_cases hw : W.natDegree = n
  · have hl : R.coeff n ≠ 0 := by
      rw [← hr,coeff_natDegree,leadingCoeff_ne_zero]
      exact ne_zero_of_natDegree_gt (show 0 < R.natDegree by omega)
    refine ⟨W.coeff n / R.coeff n,ne_of_lt (GD.degree_drop ?_ ?_ hn)⟩
    · exact (natDegree_sub_le ..).trans (max_le hw.le ((natDegree_C_mul_le ..).trans hr.le))
    rw [coeff_sub,coeff_C_mul,div_mul_cancel₀ _ hl,sub_self]
  exact ⟨0,by simpa using hw⟩

variable [CharZero K]

theorem reduce_wedge (ha : A.natDegree = 3*k) (hk : 0 < k) (hm : 0 < m)
    (hF : F.natDegree < 3*k) (hT : T.natDegree ≤ e) (hr : R.natDegree = m*k)
    (hb : (br 3 m A R).natDegree ≤ 3*k+e)
    (hc : (m:Polynomial K)*F = 3*A*T-br 3 m A W) :
    ∃ (a : K) (U : Polynomial K), U.natDegree ≤ e+1 ∧ W = U+C a*R := by
  obtain ⟨a,hd⟩ := remove_top hr (Nat.mul_pos hm hk) W
  refine ⟨a,_,?_,(sub_add_cancel W (C a*R)).symm⟩
  have hw : (br 3 m A W).natDegree ≤ 3*k+e := by
    rw [show br 3 m A W = 3*A*T-(m:Polynomial K)*F by rw [hc]; ring]
    apply (natDegree_sub_le ..).trans
    rw [← map_natCast C]
    refine max_le (natDegree_mul_le.trans (add_le_add ?_ hT))
      ((natDegree_C_mul_le ..).trans (by omega))
    rw [natDegree_mul (by norm_num) (ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega))]
    simp [ha]
  have ht := (natDegree_sub_le _ _).trans
    (max_le hw ((natDegree_C_mul_le a _).trans hb))
  rw [← br_sub] at ht
  by_contra! h
  have hu := br_degree (i := 3) (l := m)
    (ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega))
    (ne_zero_of_natDegree_gt h) (by rw [ha,mul_left_comm]; omega)
  omega

end J2.IntegralAxis
