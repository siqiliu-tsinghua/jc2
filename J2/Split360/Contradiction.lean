module

public import J2.Split360.Relations

/-! # The two heavies contradict the positive primitives -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {u v : K} {L H F G T : K[X]}

omit [CharZero K] in
private theorem scalar (hq : (quadratic u v).natDegree=2) (hl : L.natDegree ≤ 1)
    (hh : H.natDegree ≤ 2) (hd : quadratic u v ∣ 21*H-L^2) :
    ∃ w : K, 21*H-L^2=C w*quadratic u v := by
  obtain ⟨A,hA⟩ := hd
  by_cases ha : A = 0
  · exact ⟨0,by rw [hA,ha]; simp⟩
  have hs : (21*H-L^2).natDegree ≤ 2 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · rw [show (21:K[X])=C (21:K) by rw [map_ofNat]]
      exact le_trans (natDegree_C_mul_le _ _) hh
    rw [natDegree_pow]
    omega
  rw [hA,natDegree_mul (by intro h; simp [h] at hq) ha,hq] at hs
  exact ⟨A.coeff 0,by rw [← eq_C_of_natDegree_eq_zero (show A.natDegree=0 by omega),hA,mul_comm]⟩

theorem contradiction (hq : (quadratic u v).natDegree=2) (hl : L.natDegree ≤ 1)
    (hh : H.natDegree ≤ 2) (hd : quadratic u v ∣ 21*H-L^2)
    (hn : L.coeff 0 ≠ 0)
    (hf : op 3 1 5 u v F=L) (hg : op 1 0 2 u v G=H) (ht : op 3 2 4 u v T=1) : False := by
  obtain ⟨hu,h₁⟩ := linear_relation hf hl hn
  have hv := clock_relation ht hu
  have h₂ := h₁ hv
  obtain ⟨ha,hb⟩ := quadratic_relation hg hh
  obtain ⟨w,hw⟩ := scalar hq hl hh hd
  have h₀ := congrArg (fun p : K[X] => p.coeff 0) hw
  have h₃ := congrArg (fun p : K[X] => p.coeff 1) hw
  have h₄ := congrArg (fun p : K[X] => p.coeff 2) hw
  norm_num [quadratic,coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C_mul,pow_two,
    coeff_product,Finset.sum_range_succ,ha,coeff_C,coeff_X,
    coeff_eq_zero_of_natDegree_lt (show L.natDegree < 2 by omega)] at h₀ h₃ h₄
  have h₅ : w*u=8*L.coeff 0*L.coeff 1 := by
    linear_combination -2*h₃ + u*h₄ + 21*hb + L.coeff 1*h₂
  apply mul_ne_zero (show (105:K) ≠ 0 by norm_num) (pow_ne_zero 2 hn)
  linear_combination -9*h₀ - u*h₅ + w*hv - 8*L.coeff 0*h₂

end J2.Split360
