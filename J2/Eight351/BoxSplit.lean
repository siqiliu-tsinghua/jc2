module

public import J2.Eightfold.Square

/-! # Equality in the square bound forces a quadratic expression in the heavy factor -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Box
open Eightfold

variable {K : Type*} [Field K] {M H f U V : K[X]} {a b : K}

theorem square_difference (hm : M ≠ 0) (ha : a ≠ 0) (dh : H.natDegree = 3)
    (dm : M.natDegree = 6)
    (hf : C a*M = U*V) (he : U-V = C b*H^2) (hb : b ≠ 0) :
    ∃ c d : K, c ≠ 0 ∧ M = C c*(H^2+C d) := by
  have hn := hf.symm.trans_ne (mul_ne_zero (C_ne_zero.mpr ha) hm)
  have h₁ := congrArg natDegree hf
  rw [natDegree_C_mul ha,dm,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h₁
  have h₂ := natDegree_sub_le U V
  rw [he,natDegree_C_mul hb,natDegree_pow,dh] at h₂
  obtain ⟨x,y,h⟩ : ∃ x y : K, U*V = C x*H^2+C y := by
    rcases (show U.natDegree = 0 ∨ V.natDegree = 0 by omega) with hu|hv
    · obtain ⟨z,hz⟩ := natDegree_eq_zero.mp hu
      refine ⟨-z*b,z^2,?_⟩
      rw [show V = U-C b*H^2 by linear_combination -he,← hz,map_mul,map_neg,map_pow]
      ring
    obtain ⟨z,hz⟩ := natDegree_eq_zero.mp hv
    refine ⟨z*b,z^2,?_⟩
    rw [show U = V+C b*H^2 by linear_combination he,← hz,map_mul,map_pow]
    ring
  have hx : x ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_mul,zero_add] at h
    have e := congrArg natDegree (hf.trans h)
    rw [natDegree_C_mul ha,natDegree_C,dm] at e
    contradiction
  refine ⟨x/a,y/x,div_ne_zero hx ha,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr ha)
  rw [hf,h,← mul_assoc,← map_mul,mul_div_cancel₀ _ ha,mul_add,← map_mul,mul_div_cancel₀ _ hx]

theorem split [CharZero K] [IsAlgClosed K] (h : Square f H M)
    (dh : H.natDegree = 3) (dm : M.natDegree = 6) :
    ∃ c d : K, c ≠ 0 ∧ M = C c*(H^2+C d) := by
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
  exact square_difference h.light ha dh dm hf
    (show _ = C (2*v)*H^2 by rw [map_mul,map_ofNat]; ring)
    (mul_ne_zero (by norm_num) hn)

end Box

end J2.Eight351
