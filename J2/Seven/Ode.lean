module

public import J2.Seven.Transpose

/-! # The differential equation for the first surviving row -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Seven

variable {K : Type*} [Field K] {α J : K} {i j n : ℕ} {f g : Polynomial K}

def ode (α : K) (i : ℕ) (f : Polynomial K) : Polynomial K :=
  4*X*lin α*derivative f - ((24-(i:Polynomial K))*X+(i:Polynomial K)*lin α)*f

theorem power_solution (h : i = 4*j) (h' : 24 = i+4*n) (α : K) :
    ode α i (X^j*lin α^n) = 0 := by
  have hj := scaled_derivative_pow (X : Polynomial K) j
  have hn := scaled_derivative_pow (lin α) n
  rw [derivative_X] at hj
  rw [derivative_X_sub_C] at hn
  have h₁ : (i:Polynomial K) = 4*(j:Polynomial K) := by rw [h]; push_cast; rfl
  have h₂ : (24:Polynomial K) = (i:Polynomial K)+4*n := by simpa using congrArg (Nat.cast : ℕ → Polynomial K) h'
  unfold ode
  rw [derivative_mul,h₂,h₁]
  linear_combination 4*lin α^(n+1)*hj + 4*X^(j+1)*hn

variable [CharZero K]

theorem ode_vanish (ha : α ≠ 0) (hi : ¬4 ∣ i) (he : ode α i f = 0) : f = 0 := by
  by_contra hn
  obtain ⟨g,hg,hz⟩ := order_factor hn 0
  rw [map_zero,sub_zero] at hg
  let k := f.rootMultiplicity 0
  have ht : 4*lin α*((k:Polynomial K)*g+X*derivative g) -
      ((24-(i:Polynomial K))*X+(i:Polynomial K)*lin α)*g = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero k (X_ne_zero (R := K)))
    have hd := scaled_derivative_pow (X : Polynomial K) k
    rw [derivative_X] at hd
    rw [ode,hg,derivative_mul] at he
    linear_combination he - 4*lin α*g*hd
  have h₀ := congrArg (eval 0) ht
  simp only [lin,eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_ofNat,eval_natCast,eval_zero] at h₀
  have h₁ : (4:K)*k = i := by
    apply mul_right_cancel₀ (mul_ne_zero ha hz)
    linear_combination -h₀
  exact hi ⟨k,by exact_mod_cast h₁.symm⟩

theorem ode_resonance (he : ode α i f = 0) (h : i = 4*j) (h' : 24 = i+4*n) :
    ∃ b : K, f = C b * (X^j*lin α^n) := by
  by_cases hn : f = 0
  · exact ⟨0,by simp [hn]⟩
  have hh := power_solution h h' α
  have ht : X^j*lin α^n*derivative f = f*derivative (X^j*lin α^n) := by
    apply mul_left_cancel₀ (show 4*X*lin α ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) X_ne_zero) (X_sub_C_ne_zero _))
    unfold ode at hh he
    linear_combination X^j*lin α^n*he - f*hh
  obtain ⟨b,_,hb⟩ := proportional_polynomials
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero _))) hn ht
  exact ⟨b,hb⟩

/-- At order 17 the first inhomogeneous equation leaves a quartic. -/
def quartic (α : K) : Polynomial K :=
  3315*C α^4 + 10608*C α^3*lin α + 14144*C α^2*lin α^2 +
    8704*C α*lin α^3 + 2048*lin α^4

def clock (α : K) (g : Polynomial K) :=
  4*X*lin α*derivative g + (X-17*lin α)*g

omit [CharZero K] in
theorem clock_quartic (α : K) : clock α (quartic α) = C (3315*α^5) := by
  norm_num [clock,quartic,lin,derivative_mul,derivative_pow,map_ofNat]
  ring

theorem ode_seventeen (ha : α ≠ 0) (he : ode α 17 f = C J*lin α^2) :
    ∃ q : Polynomial K, f = lin α^2*q ∧ clock α q = C J := by
  let a := J/(3315*α^5)
  let q := C a*quartic α
  have hq : clock α q = C J := by
    have hc : clock α q = C a*clock α (quartic α) := by
      simp only [clock,q,derivative_mul,derivative_C]; ring
    rw [hc,clock_quartic,← map_mul,div_mul_cancel₀ _ (mul_ne_zero (by norm_num)
      (pow_ne_zero _ ha))]
  refine ⟨q,?_,hq⟩
  apply sub_eq_zero.mp
  apply ode_vanish ha (by decide : ¬4 ∣ 17)
  unfold ode at he ⊢
  unfold clock at hq
  rw [map_sub,derivative_mul,derivative_pow,derivative_X_sub_C]
  norm_num [map_ofNat] at he ⊢
  linear_combination he - lin α^2*hq

end J2.Seven
