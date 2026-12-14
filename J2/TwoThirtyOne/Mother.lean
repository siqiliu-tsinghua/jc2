module

public import J2.TwoThirtyOne.Pair
public import J2.TwoTwentyEight.Mother

/-! # The cubic clock after extracting the two fourth powers -/

@[expose] public section
noncomputable section
namespace J2.TwoThirtyOne
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K}

open TwoTwentyEight (span span_monic span_degree span_simple)

structure Mother (f M : Polynomial K) : Prop where
  factor : f = span K^4*M
  monic : M.Monic
  degree : M.natDegree = 1
  left : M.eval 0 ≠ 0
  right : M.eval 1 ≠ 0

theorem Quartics.factor (h : Quartics P Q f J) : ∃ M, Mother f M := by
  obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h.leftRoot,map_zero,sub_zero] at hg
  have hg' : g ≠ 0 := by intro he; exact hn (by simp [he])
  have ho := h.rightRoot
  rw [hg,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hg'),
    rootMultiplicity_eq_zero (by simp [IsRoot]),zero_add] at ho
  obtain ⟨M,hm,hr⟩ := order_factor hg' 1
  rw [ho,map_one] at hm
  have hf : f = span K^4*M := by rw [hg,hm,span,mul_pow,mul_assoc]
  have hu : M.Monic := (span_monic.pow 4).of_mul_monic_left (hf ▸ h.monic)
  refine ⟨_,hf,hu,?_,?_,hr⟩
  · have hd := h.degree
    rw [hf,natDegree_mul (span_monic.pow 4).ne_zero hu.ne_zero,
      natDegree_pow,span_degree] at hd
    omega
  intro he
  exact hn (by rw [hm,eval_mul,he,mul_zero])

theorem Mother.clock [CharZero K] [IsAlgClosed K] (hm : Mother f M) (h : Quartics P Q f J) :
    ∃ T : Polynomial K, T.natDegree = 3 ∧
      5*derivative (span K)*M*T-span K*derivative M*T-3*span K*M*derivative T = 1 := by
  obtain ⟨U,hu⟩ := h.clock
  have hn := mul_ne_zero (span_monic (K:=K)).ne_zero hm.monic.ne_zero
  have hz : span K*M ∣ f := by
    rw [hm.factor]
    exact mul_dvd_mul (dvd_pow_self _ (by decide)) (dvd_refl _)
  have hd : span K*M ∣ U := by
    apply GD.dvd_of_orders hn
    intro z
    by_cases ht : (span K*M).IsRoot z
    · have ha := (rootMultiplicity_pos hu.nonzero).mpr
        (hu.at_root (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ht).trans hz))).1
      suffices (span K*M).rootMultiplicity z ≤ 1 from this.trans ha
      by_cases h₀ : z = 0
      · subst z
        rw [rootMultiplicity_mul hn,rootMultiplicity_eq_zero hm.left,add_zero]
        exact span_simple _
      by_cases h₁ : z = 1
      · subst z
        rw [rootMultiplicity_mul hn,rootMultiplicity_eq_zero hm.right,add_zero]
        exact span_simple _
      rw [rootMultiplicity_mul hn,rootMultiplicity_eq_zero (p := span K)
        (by simp [IsRoot,span,h₀,sub_ne_zero.mpr h₁]),zero_add]
      exact (order_le_degree M z).trans_eq hm.degree
    rw [rootMultiplicity_eq_zero ht]
    omega
  obtain ⟨T,hT⟩ := hd
  have ht : T ≠ 0 := right_ne_zero_of_mul (hT ▸ hu.nonzero)
  have hh := natDegree_mul hn ht
  rw [← hT,natDegree_mul span_monic.ne_zero hm.monic.ne_zero,span_degree,hm.degree] at hh
  refine ⟨T,?_,?_⟩
  · have he := hu.degree (by rw [h.degree]; decide) (by omega)
    rw [h.degree] at he
    omega
  have he := hu.eqn
  rw [hT,hm.factor,map_one,derivative_mul,derivative_pow,derivative_mul,derivative_mul] at he
  apply mul_left_cancel₀ hu.nz
  rw [hm.factor]
  norm_num [map_ofNat] at he
  linear_combination he

variable [CharZero K]

private theorem compatibility {c : K} (hd : T.natDegree = 3)
    (he : 5*derivative (span K)*(X+C c)*T - span K*derivative (X+C c)*T -
      3*span K*(X+C c)*derivative T = 1) :
    7*c^4+14*c^3+6*c^2-c+1 = 0 := by
  have he' : C (-5*c)*T+C (10*c-4)*(X^1*T)+C 9*(X^2*T) +
      C (3*c)*(X^1*derivative T)+C (3-3*c)*(X^2*derivative T) -
      C 3*(X^3*derivative T) = 1 := by
    simp only [span,derivative_mul,derivative_sub,derivative_add,derivative_X,derivative_one,
      derivative_C] at he
    simp only [map_mul,map_sub,map_neg,map_ofNat]
    linear_combination he
  have h₀ := congrArg (fun p : Polynomial K => p.coeff 0) he'
  have h₁ := congrArg (fun p : Polynomial K => p.coeff 1) he'
  have h₂ := congrArg (fun p : Polynomial K => p.coeff 2) he'
  have h₃ := congrArg (fun p : Polynomial K => p.coeff 3) he'
  have h₄ := congrArg (fun p : Polynomial K => p.coeff 4) he'
  have ht : T.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow_mul',coeff_derivative,coeff_one]
    at h₀ h₁ h₂ h₃ h₄
  norm_num [ht] at h₀ h₁ h₂ h₃ h₄
  linear_combination -(7*c^4+14*c^3+6*c^2-c+1)*h₀ -
    c*(14*c^3+30*c^2+15*c-5)/4*h₁ - c^2*(2*c^2+5*c+5)/2*h₂ +
    c^3*(c+5)/4*h₃ - c^4*h₄

theorem Mother.distinct [IsAlgClosed K] (hm : Mother f M) (h : Quartics P Q f J) :
    M.eval 0 ^ 4 + M.eval 1 ^ 4 ≠ 0 := by
  obtain ⟨T,ht,he⟩ := hm.clock h
  intro hn
  let c := M.coeff 0
  have hx : M = X+C c := hm.monic.eq_X_add_C hm.degree
  rw [hx] at he hn
  rw [eval_add,eval_X,eval_C,zero_add,eval_add,eval_X,eval_C] at hn
  have hg := compatibility ht he
  have hz : (35:K) = 0 := by
    linear_combination (12*c^2+12*c+22)*hg + (-42*c^2-42*c+13)*hn
  exact (by norm_num : (35:K) ≠ 0) hz

theorem Mother.distinct_square [IsAlgClosed K] (hm : Mother f M) (h : Quartics P Q f J) :
    M.eval 0 ^ 2 + M.eval 1 ^ 2 ≠ 0 := by
  obtain ⟨T,ht,he⟩ := hm.clock h
  intro hn
  let c := M.coeff 0
  have hx : M = X+C c := hm.monic.eq_X_add_C hm.degree
  rw [hx] at he hn
  rw [eval_add,eval_X,eval_C,zero_add,eval_add,eval_X,eval_C] at hn
  have hg := compatibility ht he
  have hz : (13:K) = 0 := by
    linear_combination 4*hg + (-14*c^2-14*c+9)*hn
  exact (by norm_num : (13:K) ≠ 0) hz

end J2.TwoThirtyOne
