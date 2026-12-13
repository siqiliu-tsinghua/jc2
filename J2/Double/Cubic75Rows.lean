module

public import J2.Double.CubicFactor
public import J2.Univariate.Valuation

/-! # The two Euler equations for the twofold root at (50,75) -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Double.Cubic

variable {K : Type*} [Field K] {S T L : Plane K} {G F E : Polynomial K} {J : K}

structure TwoRows (F E G : Polynomial K) : Prop where
  low : X^20 ∣ F
  degree : F.natDegree = 21
  nonzero : F.coeff 21 ≠ 0
  div : X^21 ∣ E
  bound : E.natDegree ≤ 23
  link : E.coeff 21 = F.coeff 21 * G.eval 0

variable [CharZero K]

theorem two_rows (hJ : J ≠ 0) (hG : G.natDegree ≤ 2)
    (hf : C J*X^21 = -3*eulerOp 20 1 F)
    (he : C J*(X^21*(-(2:Polynomial K)*G)) = -3*eulerOp 65 3 E) :
    TwoRows F E G := by
  have h₁ : eulerOp 20 1 F = C (-3:K)⁻¹*(C J*X^21) :=
    euler_scaled (by norm_num) (by rw [map_neg,map_ofNat]; exact hf.symm)
  have h₂ : eulerOp 65 3 E = C (-3:K)⁻¹*(C J*(X^21*(-(2:Polynomial K)*G))) :=
    euler_scaled (by norm_num) (by rw [map_neg,map_ofNat]; exact he.symm)
  have h₃ : F.natDegree ≤ 21 := by
    apply euler_degree h₁ _ (by intro i hi; omega)
    exact (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans
      (by rw [natDegree_X_pow]))
  have h₄ := congrArg (fun p : Polynomial K => p.coeff 21) hf
  have h₅ := congrArg (fun p : Polynomial K => p.coeff 21) he
  simp only [neg_mul,coeff_neg,coeff_ofNat_mul,coeff_eulerOp,coeff_C_mul_X_pow]
    at h₄
  rw [coeff_C_mul,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_zero_eq_eval_zero,eval_mul,eval_neg,eval_ofNat,neg_mul (3:Polynomial K),
    coeff_neg,coeff_ofNat_mul,coeff_eulerOp] at h₅
  norm_num at h₄ h₅
  have hn : F.coeff 21 ≠ 0 := fun hz => hJ (by rw [hz] at h₄; simpa using h₄)
  refine ⟨euler_dvd h₁ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (pow_dvd_pow _ (by decide)) _) _) (by intro i hi; omega),
    natDegree_eq_of_le_of_coeff_ne_zero h₃ hn,hn,
    euler_dvd h₂ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_right _ _) _) _) (by intro i hi; omega),?_,?_⟩
  · apply euler_degree h₂ _ (by intro i hi; omega)
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow,← map_ofNat (C : K →+* Polynomial K),← map_neg]
    have := natDegree_C_mul_le (-2:K) G
    omega
  · linear_combination (-1/6) * h₅ + (G.eval 0/3)*h₄

local notation "A" => slice S 1
local notation "B" => slice S 0
local notation "U" => slice T 2
local notation "V" => slice T 1
local notation "W" => slice T 0
local notation "R" => (T^2-S*L)

theorem compare75 (h : Small 5 3 2 21 2 1 S T L G J) :
    rem2 A U V W = 0 ∧ rem1 A B U V W = 0 ∧
      TwoRows (U^3-3*rem0 B U V W) (U^2*V) G := by
  have hh := (bound_moveY G).pow 2
  have h₄ := fourth h
  have h₃ := third h
  rw [hh.slice_zero (by decide),mul_zero,mul_zero] at h₄ h₃
  have h₂ := euler_zero ((mul_eq_zero.mp h₄.symm).resolve_left (by norm_num)) (by decide)
  have h₁ := euler_zero ((mul_eq_zero.mp h₃.symm).resolve_left (by norm_num)) (by decide)
  refine ⟨(r2 h).symm.trans h₂,(r1 h).symm.trans h₁,two_rows h.jn h.gp ?_ ?_⟩
  · have he := second h h₂ h₁
    rw [slice_moveY_pow,mul_one] at he
    exact he
  · have he := first h h₂ h₁
    rw [show slice (moveY G^2) 1 = -(2:Polynomial K)*G by
      have h' := slice_moveY_next G 1
      norm_num at h' ⊢
      exact h'] at he
    exact he

end J2.Double.Cubic
