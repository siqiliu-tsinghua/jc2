module

public import J2.IntegralAxis.Cramer

/-! # The affine infinitesimal action in the first variation -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}

def flow (k i : ℕ) (s u : K) (A : Polynomial K) :=
  (C s*X+C u)*derivative A-C ((i:K)*k*s)*A

def push (k i : ℕ) (s u : K) (A : Polynomial K) :=
  flow k i s u A+C s*A

theorem coeff_flow (k i : ℕ) (s u : K) (A : Polynomial K) (n : ℕ) :
    (flow k i s u A).coeff n = ((n:K)-i*k)*s*A.coeff n+((n:K)+1)*u*A.coeff (n+1) := by
  rw [flow,add_mul,mul_assoc,← GD.radial,coeff_sub,coeff_add,coeff_C_mul,GD.radial_coeff,
    coeff_C_mul,coeff_C_mul,coeff_derivative]
  ring

theorem flow_le (k i : ℕ) (s u : K) (A : Polynomial K) :
    (flow k i s u A).natDegree ≤ A.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_flow,coeff_eq_zero_of_natDegree_lt hn,
    coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < n+1)]
  ring

theorem flow_drop {i : ℕ} (s u : K) (ha : A.natDegree ≤ i*k) (hi : 0 < i*k) :
    (flow k i s u A).natDegree < i*k := by
  apply GD.degree_drop ((flow_le ..).trans ha) _ hi
  rw [coeff_flow,Nat.cast_mul,coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i*k+1)]
  ring

theorem shear_formula (k : ℕ) (s u d a : K) (A B : Polynomial K) :
    3*A*C d - br 3 6 A (C s*X+C u+C a*A^2) =
      6*flow k 3 s u A+3*(C (d-(1-6*k)*s)*A) ∧
    4*B*C d - br 4 6 B (C s*X+C u+C a*A^2) =
      6*flow k 4 s u B+4*(C (d-(1-6*k)*s)*B)+2*C a*A*br 3 4 A B := by
  simp only [br,flow,derivative_mul,derivative_pow,map_add,derivative_X,derivative_C,
    map_sub,map_mul,map_natCast,map_one,map_ofNat,Nat.cast_ofNat]
  constructor <;> ring

variable [CharZero K]

theorem Rows.flow_first (hr : Rows A B F G H I M N j h U V)
    (hj : j ≠ 0) (ha : A.natDegree = 3*k) (hf : F.natDegree < 3*k) :
    ∃ s u a : K, h = j*((1-6*k)*s) ∧ F = flow k 3 s u A ∧ G = flow k 4 s u B+C a*A := by
  have hk : 0 < k := by omega
  have hh : C h = C j*C (h/j) := by rw [← map_mul,mul_div_cancel₀ _ hj]
  obtain ⟨W,h₁,h₂⟩ := cramer (m := 6) (by decide : 1 ≤ 3) rfl hj hr.angle (hr.first.trans hh)
  have hz : br 3 6 A (A^2) = 0 := by
    simp only [br,derivative_pow,Nat.cast_ofNat,map_ofNat]; ring
  obtain ⟨a,T,ht,rfl⟩ := reduce_wedge ha hk (by decide) hf
    (natDegree_C _).le (R := A^2) (by rw [natDegree_pow,ha]; omega) (by simp [hz]) h₁
  rw [eq_X_add_C_of_natDegree_le_one ht] at h₁ h₂
  obtain ⟨hp,hq⟩ := shear_formula k (T.coeff 1) (T.coeff 0) (h/j) a A B
  rw [hp,Nat.cast_ofNat] at h₁
  rw [hq,Nat.cast_ofNat,hr.angle] at h₂
  have hw := congrArg (fun f : Polynomial K => f.coeff (3*k)) h₁
  have ht' := flow_drop (T.coeff 1) (T.coeff 0) ha.le (by omega)
  simp only [coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt hf,
    coeff_eq_zero_of_natDegree_lt ht',mul_zero,zero_add] at hw
  have hn : A.coeff (3*k) ≠ 0 := by
    rw [← ha,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hw.symm).resolve_left
    (by norm_num))).resolve_right hn)
  refine ⟨T.coeff 1,T.coeff 0,a*j/3,?_,?_,?_⟩
  · rw [← he,mul_div_cancel₀ _ hj]
  · rw [he,sub_self,map_zero C,zero_mul,mul_zero,add_zero] at h₁
    exact mul_left_cancel₀ (by norm_num : (6:Polynomial K) ≠ 0) h₁
  rw [he,sub_self,map_zero C,zero_mul,mul_zero,add_zero] at h₂
  have he' : 3*C (a*j/3) = C a*C j := by
    rw [← map_ofNat C,← map_mul,← map_mul,mul_div_cancel₀ _ (by norm_num : (3:K) ≠ 0)]
  apply mul_left_cancel₀ (by norm_num : (6:Polynomial K) ≠ 0)
  linear_combination h₂ - 2*A*he'

end J2.IntegralAxis
