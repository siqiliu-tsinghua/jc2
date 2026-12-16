module

public import J2.IntegralTwo.Rows
public import J2.IntegralAxis.Flow

/-! # Affine motion of the first row after removal of a square -/

@[expose] public section
noncomputable section
namespace J2.IntegralTwo
open Polynomial IntegralAxis Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}

variable {m e : ℕ}

theorem solve (hn : n ≤ 2) (hm : n+m = 7) (hj : j ≠ 0)
    (ha : br 2 5 A B = C j) (hv : vari n A B F G = C j*T) :
    ∃ W, (m:Polynomial K)*F = 2*A*T-br 2 m A W ∧
      (m:Polynomial K)*G = 5*B*T-br 5 m B W := by
  let W := C j⁻¹*(2*A*G-5*B*F)
  have hw : C j*W = 2*A*G-5*B*F := by
    unfold W
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hj,map_one,one_mul]
  have hm' : (m:Polynomial K) = 7-n := eq_sub_of_add_eq (by rw [add_comm,← Nat.cast_add,hm]; norm_num)
  have hj' := C_ne_zero.mpr hj
  refine ⟨W,?_,?_⟩
  · apply mul_left_cancel₀ hj'
    rw [mul_sub,← br_scale,hw,mul_left_comm (C j),mul_left_comm (C j) (2*A),← hv,← ha,hm']
    simp only [vari,br,hm',Nat.cast_sub hn,Nat.cast_sub (by omega : n ≤ 5),
      Nat.cast_ofNat,map_sub,derivative_mul,derivative_ofNat]
    ring
  apply mul_left_cancel₀ hj'
  rw [mul_sub,← br_scale,hw,mul_left_comm (C j),mul_left_comm (C j) (5*B),← hv,← ha,hm']
  simp only [vari,br,hm',Nat.cast_sub hn,Nat.cast_sub (by omega : n ≤ 5),
    Nat.cast_ofNat,map_sub,derivative_mul,derivative_ofNat]
  ring

variable [CharZero K]

theorem wedge (ha : A.natDegree = 2*k) (hk : 0 < k) (hm : 0 < m)
    (hF : F.natDegree < 2*k) (hT : T.natDegree ≤ e) (hr : R.natDegree = m*k)
    (hb : (br 2 m A R).natDegree ≤ 2*k+e)
    (hc : (m:Polynomial K)*F = 2*A*T-br 2 m A W) :
    ∃ (a : K) (U : Polynomial K), U.natDegree ≤ e+1 ∧ W = U+C a*R := by
  obtain ⟨a,hd⟩ := remove_top hr (Nat.mul_pos hm hk) W
  refine ⟨a,_,?_,(sub_add_cancel W (C a*R)).symm⟩
  have hw : (br 2 m A W).natDegree ≤ 2*k+e := by
    rw [show br 2 m A W = 2*A*T-(m:Polynomial K)*F by rw [hc]; ring]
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
  have hu := br_degree (i := 2) (l := m)
    (ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega))
    (ne_zero_of_natDegree_gt h) (by rw [ha,mul_left_comm]; omega)
  omega


omit [CharZero K] in
theorem first_formula (k : ℕ) (s u d a : K) (A B : Polynomial K) :
    2*A*C d - br 2 6 A (C s*X+C u+C a*A^3) =
      6*flow k 2 s u A+2*(C (d-(1-6*k)*s)*A) ∧
    5*B*C d - br 5 6 B (C s*X+C u+C a*A^3) =
      6*flow k 5 s u B+5*(C (d-(1-6*k)*s)*B)+3*C a*A^2*br 2 5 A B := by
  simp only [br,flow,derivative_mul,derivative_pow,map_add,derivative_X,derivative_C,
    map_sub,map_mul,map_natCast,map_one,map_ofNat,Nat.cast_ofNat]
  constructor <;> ring


theorem System.flow_first (hr : System A B F G H I N j h U V)
    (hj : j ≠ 0) (ha : A.natDegree = 2*k) (hf : F.natDegree < 2*k) :
    ∃ s u a : K, h = j*((1-6*k)*s) ∧ F = flow k 2 s u A ∧ G = flow k 5 s u B+C a*A^2 := by
  have hk : 0 < k := by omega
  have hh : C h = C j*C (h/j) := by rw [← map_mul,mul_div_cancel₀ _ hj]
  obtain ⟨W,h₁,h₂⟩ := solve (m := 6) (by decide : 1 ≤ 2) rfl hj hr.angle (hr.first.trans hh)
  have hz : br 2 6 A (A^3) = 0 := by
    simp only [br,derivative_pow,Nat.cast_ofNat,map_ofNat]; ring
  obtain ⟨a,T,ht,rfl⟩ := wedge ha hk (by decide) hf
    (natDegree_C _).le (R := A^3) (by rw [natDegree_pow,ha]; omega) (by simp [hz]) h₁
  rw [eq_X_add_C_of_natDegree_le_one ht] at h₁ h₂
  obtain ⟨hp,hq⟩ := first_formula k (T.coeff 1) (T.coeff 0) (h/j) a A B
  rw [hp,Nat.cast_ofNat] at h₁
  rw [hq,Nat.cast_ofNat,hr.angle] at h₂
  have hw := congrArg (fun f : Polynomial K => f.coeff (2*k)) h₁
  have ht' := flow_drop (T.coeff 1) (T.coeff 0) ha.le (by omega)
  simp only [coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt hf,
    coeff_eq_zero_of_natDegree_lt ht',mul_zero,zero_add] at hw
  have hn : A.coeff (2*k) ≠ 0 := by
    rw [← ha,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hw.symm).resolve_left
    (by norm_num))).resolve_right hn)
  refine ⟨T.coeff 1,T.coeff 0,a*j/2,?_,?_,?_⟩
  · rw [← he,mul_div_cancel₀ _ hj]
  · rw [he,sub_self,map_zero C,zero_mul,mul_zero,add_zero] at h₁
    exact mul_left_cancel₀ (by norm_num : (6:Polynomial K) ≠ 0) h₁
  rw [he,sub_self,map_zero C,zero_mul,mul_zero,add_zero] at h₂
  have he' : 2*C (a*j/2) = C a*C j := by
    rw [← map_ofNat C,← map_mul,← map_mul,mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0)]
  apply mul_left_cancel₀ (by norm_num : (6:Polynomial K) ≠ 0)
  linear_combination h₂ - 3*A^2*he'

end J2.IntegralTwo
