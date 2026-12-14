module

public import J2.Eightfold.Paired

/-! # Factoring the light polynomial by the common square -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial

variable {K : Type*} [Field K] {f H M U V : Polynomial K} {a b : K} {k : ℕ}

theorem lower_factor (hm : M ≠ 0) (ha : a ≠ 0) (dh : H.natDegree = 2)
    (dm : M.natDegree = k+4) (hk : k ≤ 4)
    (hf : C a*M = U*V) (he : U-V = C b*H^2) (hb : b ≠ 0) :
    ∃ (L : Polynomial K) (c d : K), L.natDegree = k ∧
      M = C c*(L*(L+C d*H^2)) := by
  have hn := hf.symm.trans_ne (mul_ne_zero (C_ne_zero.mpr ha) hm)
  have h₁ := congrArg natDegree hf
  rw [natDegree_C_mul ha,dm,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h₁
  have h₂ := congrArg natDegree he
  rw [natDegree_C_mul hb,natDegree_pow,dh] at h₂
  have h₃ := natDegree_sub_le U V
  have h₄ : U.natDegree = k ∨ V.natDegree = k := by
    rcases lt_trichotomy U.natDegree V.natDegree with h|h|h
    · rw [natDegree_sub_eq_right_of_natDegree_lt h] at h₂
      omega
    · omega
    rw [natDegree_sub_eq_left_of_natDegree_lt h] at h₂
    omega
  have hr : M = C a⁻¹*(U*V) := by rw [← hf,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  rcases h₄ with hu|hv
  · refine ⟨U,a⁻¹,-b,hu,?_⟩
    rw [map_neg,neg_mul,← sub_eq_add_neg,show U-C b*H^2 = V by linear_combination he]
    exact hr
  refine ⟨V,a⁻¹,b,hv,?_⟩
  rw [hr,show V+C b*H^2 = U by linear_combination -he,mul_comm V U]

variable [CharZero K] [IsAlgClosed K]

theorem Square.split (h : Square f H M) (dh : H.natDegree = 2)
    (dm : M.natDegree = k+4) (hk : k ≤ 4) :
    ∃ (L : Polynomial K) (c d : K), L.natDegree = k ∧
      M = C c*(L*(L+C d*H^2)) := by
  have hm : 0 < M.natDegree := by omega
  obtain ⟨E,a,b,ha,he⟩ := h.eqn
  by_cases hb : b = 0
  · rw [hb,map_zero,zero_mul,sub_zero] at he
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root M (degree_ne_of_natDegree_ne hm.ne')
    have ho := (rootMultiplicity_pos h.light).mpr hz
    have ho' := h.orders z
    rw [← map_ofNat (C : K →+* Polynomial K) 3] at he
    have hne := mul_ne_zero (C_ne_zero.mpr ha) h.light
    have hc := congrArg (rootMultiplicity z) he
    have hn : C (3:K)*E^2 ≠ 0 := he.trans_ne hne
    have hE : E ≠ 0 := by rintro rfl; simp at hn
    rw [rootMultiplicity_mul hn,rootMultiplicity_mul hne,
      rootMultiplicity_C,rootMultiplicity_C,order_pow hE] at hc
    omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (3:K) (by decide : 0 < 2)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (-b) (by decide : 0 < 2)
  have hn : v ≠ 0 := by rintro rfl; simp [hb] at hv
  have hf : C a*M = (C t*E+C v*H^2)*(C t*E-C v*H^2) := by
    rw [← sq_sub_sq,mul_pow,mul_pow,← map_pow,← map_pow,ht,hv,map_ofNat,map_neg]
    linear_combination -he
  exact lower_factor h.light ha dh dm hk hf
    (show _ = C (2*v)*H^2 by rw [map_mul,map_ofNat]; ring)
    (mul_ne_zero (by norm_num) hn)

end J2.Eightfold
