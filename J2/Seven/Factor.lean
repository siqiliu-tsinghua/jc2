module

public import J2.Seven.Quartic
public import J2.Seven.Eliminate

/-!
# The determinant is constant

A zero of the determinant k would be a common zero of a and G,
hence a double zero of the quartic q = aG. Divide the square identity
by the resulting nonzero constant and split the two squares.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Seven

variable {K : Type*} [Field K] {α J c κ ν : K} {a G k W q : Polynomial K}

theorem det_constant [IsAlgClosed K] (hj : J ≠ 0) (he : clock α (a*G) = C J)
    (hd : a ∣ G+3*lin α*k) (hk : k ∣ a^6) :
    ∃ κ : K, κ ≠ 0 ∧ k = C κ := by
  have hn (γ : K) : k.eval γ ≠ 0 := by
    intro hz
    have h₀ := eval_eq_zero_of_dvd_of_eval_eq_zero hk hz
    rw [eval_pow] at h₀
    have ha := eq_zero_of_pow_eq_zero h₀
    have hg := eval_eq_zero_of_dvd_of_eval_eq_zero hd ha
    rw [eval_add,eval_mul,hz,mul_zero,add_zero] at hg
    have hh := (clock_simple hj he (γ := γ) (by rw [eval_mul,ha,zero_mul])).2
    apply hh
    rw [derivative_mul,eval_add,eval_mul,eval_mul,hg,ha,zero_mul,mul_zero,zero_add]
  have ht : k ≠ 0 := by intro hh; exact hn 0 (by rw [hh,eval_zero])
  have h₀ : k.natDegree = 0 := by
    by_contra h'
    obtain ⟨γ,hγ⟩ := IsAlgClosed.exists_root k (by rw [degree_eq_natDegree ht]; simp [h'])
    exact hn γ hγ
  have h₁ := eq_C_of_natDegree_eq_zero h₀
  exact ⟨_,fun hh => ht (by rw [h₁,hh,map_zero]),h₁⟩

def prod (α κ : K) (G : Polynomial K) := lin α*(G-lin α*C κ)

theorem prod_first (α κ : K) (G : Polynomial K) :
    (prod α κ G).eval α = 0 ∧ (derivative (prod α κ G)).eval α = G.eval α := by
  simp [prod,lin,derivative_mul]

variable [CharZero K] [IsAlgClosed K]

theorem factor (hk : κ ≠ 0)
    (hw : 3*W^2 = 3*C κ^2*lin α*(G-lin α*C κ)-a^4*(C c*X^4))
    (hg : G.eval α ≠ 0) :
    ∃ (ν : K) (U : Polynomial K), ν ≠ 0 ∧
      U^2 = prod α κ G + (C ν*X^2*a^2)^2 := by
  obtain ⟨ν,hν⟩ := IsAlgClosed.exists_pow_nat_eq (-c/(3*κ^2)) (by decide : 0 < 2)
  have ht : 3*C κ^2*C ν^2 = -C c := by
    have he := congrArg (C : K →+* Polynomial K)
      ((eq_div_iff (mul_ne_zero (by norm_num : (3:K) ≠ 0) (pow_ne_zero _ hk))).mp hν)
    rw [map_mul,map_mul,map_pow,map_pow,map_ofNat,map_neg,mul_comm] at he
    exact he
  let U := C κ⁻¹*W
  have hu : U^2 = prod α κ G + (C ν*X^2*a^2)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:Polynomial K) ≠ 0)
      (pow_ne_zero 2 (C_ne_zero.mpr hk)))
    rw [mul_assoc,← mul_pow,show C κ*U = W by
      unfold U; rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hk,map_one,one_mul]]
    unfold prod
    linear_combination hw - X^4*a^4*ht
  refine ⟨ν,U,?_,hu⟩
  intro hn
  rw [hn,map_zero,zero_mul,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] at hu
  obtain ⟨h₀,h₁⟩ := prod_first α κ G
  rw [← hu,eval_pow] at h₀
  rw [← hu,derivative_pow,eval_mul,eval_mul,eval_pow,eq_zero_of_pow_eq_zero h₀] at h₁
  simp at h₁
  exact hg h₁.symm

omit [IsAlgClosed K] in
theorem split_square {M Z : Polynomial K} (hm : M ≠ 0)
    (he : W^2 = M + Z^2) (hd : M.natDegree ≤ 4) (hl : 4 ≤ Z.natDegree) :
    Z.natDegree = 4 ∧ ∀ γ, (derivative Z).eval γ = 0 → (derivative M).eval γ = 0 := by
  let U := W-Z
  let V := W+Z
  have h : M = U*V := by unfold U V; linear_combination -he
  have hn : U*V ≠ 0 := h ▸ hm
  have ht : V-U = C (2:K)*Z := by unfold U V; rw [map_ofNat]; ring
  have hd' := natDegree_sub_le V U
  rw [ht,natDegree_C_mul (by norm_num)] at hd'
  rw [h,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hd
  refine ⟨by omega,?_⟩
  intro γ hγ
  have hh := congrArg (eval γ) (congrArg derivative ht)
  simp only [map_sub,derivative_mul,derivative_C,eval_sub,eval_mul,hγ,mul_zero,zero_mul,
    zero_add,sub_eq_zero] at hh
  rw [h,derivative_mul,eval_add,eval_mul,eval_mul]
  rcases show U.natDegree = 0 ∨ V.natDegree = 0 by omega with hu|hv
  · rw [hh,derivative_of_natDegree_zero hu,eval_zero,mul_zero,zero_mul,add_zero]
  · rw [← hh,derivative_of_natDegree_zero hv,eval_zero,mul_zero,zero_mul,add_zero]

omit [IsAlgClosed K] in
theorem degree_one (hk : κ ≠ 0) (hg : G.eval α ≠ 0) (hd : (a*G).natDegree = 4)
    (hv : ν ≠ 0) (he : W^2 = prod α κ G + (C ν*X^2*a^2)^2) :
    a.natDegree = 1 ∧ ∀ γ, a.eval γ = 0 → (derivative (prod α κ G)).eval γ = 0 := by
  have hn : a*G ≠ 0 := by intro h; rw [h,natDegree_zero] at hd; contradiction
  have ha := left_ne_zero_of_mul hn
  rw [natDegree_mul ha (right_ne_zero_of_mul hn)] at hd
  have hd' : (lin α*C κ).natDegree = 1 := by rw [natDegree_mul_C hk,natDegree_X_sub_C]
  have hm : G-lin α*C κ ≠ 0 := by
    intro h
    have := congrArg (eval α) (sub_eq_zero.mp h)
    simp [lin,hg] at this
  have hm' : prod α κ G ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) hm
  have h₀ : (prod α κ G).natDegree = 1+(G-lin α*C κ).natDegree := by
    rw [prod,natDegree_mul (X_sub_C_ne_zero _) hm,natDegree_X_sub_C]
  have hx : X^2 ≠ (0:Polynomial K) := pow_ne_zero _ X_ne_zero
  have h₁ : (C ν*X^2*a^2).natDegree = 2+2*a.natDegree := by
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hv) hx) (pow_ne_zero _ ha),
      natDegree_C_mul hv,natDegree_pow,natDegree_pow,natDegree_X]
  by_cases ht : a.natDegree = 0
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)] at h₀
    have ht' := congrArg natDegree he
    rw [natDegree_pow,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_pow]; omega)] at ht'
    omega
  have hle := natDegree_sub_le G (lin α*C κ)
  obtain ⟨h₂,h₃⟩ := split_square hm' he (by omega) (by omega)
  refine ⟨by omega,fun γ hγ => h₃ γ ?_⟩
  rw [derivative_mul,derivative_pow a]
  simp [hγ]

end J2.Seven
