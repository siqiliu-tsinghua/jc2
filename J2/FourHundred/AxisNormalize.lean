module

public import J2.FourHundred.AxisEquation

/-! # Affine normalization of the two axis polynomials -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {z J v : K}
    {f p q : K[X]} {m n i j N a b : ℕ}

structure Normal (p q : K[X]) : Prop extends Gaps p q where
  monic : p.Monic
  monicQ : q.Monic
  depressed : p.coeff 8 = 0
  relation : Equation p q
  regular : IsCoprime (derivative p) (derivative q)

theorem Gap.divide (h : Gap m p q) (hm : 2 ≤ m) :
    ∃ t u : K[X], q = p*t+u ∧ u.natDegree+2 ≤ m := by
  obtain ⟨u,hu,he,t,ht⟩ := h
  refine ⟨t,u,sub_eq_iff_eq_add.mp ht,?_⟩
  by_cases hz : u = 0
  · rw [hz,natDegree_zero]; omega
  have hd := (natDegree_lt_iff_degree_lt hz).mpr hu
  by_contra! hn
  rw [show m-1 = u.natDegree by omega,coeff_natDegree,leadingCoeff_eq_zero] at he
  rw [he,natDegree_zero] at hn
  omega

theorem Gap.shift (h : Gap m p q) (hm : 2 ≤ m) {a : K} (ha : a ≠ 0) (b t : K) :
    Gap m (C a*p.comp (X+C t)) (C b*q.comp (X+C t)) := by
  obtain ⟨s,u,rfl,hd⟩ := h.divide hm
  have hu : (C b*u.comp (X+C t)).natDegree < m-1 :=
    lt_of_le_of_lt (natDegree_C_mul_le ..) (by rw [natDegree_comp,natDegree_X_add_C]; omega)
  refine ⟨_,degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by omega :
    (C b*u.comp (X+C t)).natDegree < m)),coeff_eq_zero_of_natDegree_lt hu,?_⟩
  refine ⟨C a⁻¹*C b*s.comp (X+C t),?_⟩
  rw [add_comp,mul_comp]
  have he : C a*C a⁻¹ = (1:K[X]) := by rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  linear_combination -C b*p.comp (X+C t)*s.comp (X+C t)*he

theorem Gaps.shift (h : Gaps p q) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (t : K) :
    Gaps (C a*p.comp (X+C t)) (C b*q.comp (X+C t)) := by
  refine ⟨by rw [natDegree_C_mul ha,natDegree_comp,h.dp,natDegree_X_add_C],
    by rw [natDegree_C_mul hb,natDegree_comp,h.dq,natDegree_X_add_C],?_,
    h.up.shift (by decide) ha b t,?_⟩
  · rw [mul_pow,← map_pow,← pow_comp]
    exact h.down.shift (by decide) hb (a^2) t
  · rw [mul_pow,mul_pow,← map_pow,← map_pow,← pow_comp,← pow_comp]
    exact h.square.shift (by decide) (pow_ne_zero 2 ha) (b^2:K) t

theorem shift_regular (h : IsCoprime (derivative p) (derivative q))
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (t : K) :
    IsCoprime (derivative (C a*p.comp (X+C t))) (derivative (C b*q.comp (X+C t))) := by
  obtain ⟨u,v,he⟩ := h
  refine ⟨C a⁻¹*u.comp (X+C t),C b⁻¹*v.comp (X+C t),?_⟩
  have hg := congrArg (fun f : K[X] => f.comp (X+C t)) he
  simp only [add_comp,mul_comp,one_comp] at hg
  simp only [derivative_mul,derivative_C,zero_mul,zero_add,derivative_comp,
    map_add,derivative_X,add_zero]
  have h₁ : C a⁻¹*C a = (1:K[X]) := by rw [← map_mul,inv_mul_cancel₀ ha,map_one]
  have h₂ : C b⁻¹*C b = (1:K[X]) := by rw [← map_mul,inv_mul_cancel₀ hb,map_one]
  linear_combination u.comp (X+C t)*(derivative p).comp (X+C t)*h₁ +
    v.comp (X+C t)*(derivative q).comp (X+C t)*h₂ + hg

theorem Equation.translate (h : Equation p q) (t : K) :
    Equation (p.comp (X+C t)) (q.comp (X+C t)) := by
  obtain ⟨a,b,c,d,e,f,g,hd⟩ := h
  refine ⟨a,b,c,d,e,f,g,?_⟩
  have hl := (Nat.mul_le_mul_right (X+C t).natDegree hd)
  rw [← natDegree_comp,natDegree_X_add_C,mul_one] at hl
  simpa only [sub_comp,mul_comp,pow_comp,C_comp,one_comp,one_mul,mul_one] using hl

theorem depress [CharZero K] (hp : p.natDegree = 9) (hm : p.Monic) :
    ∃ u : K, (p.comp (X+C u)).coeff 8 = 0 := by
  refine ⟨-p.coeff 8 / 9,?_⟩
  have hc : p.coeff 9 = 1 := by rw [← hp,coeff_natDegree,hm.leadingCoeff]
  conv_lhs => arg 1; arg 1; rw [p.as_sum_range_C_mul_X_pow,hp]
  norm_num [Finset.sum_range_succ,add_comp,mul_comp,pow_comp,coeff_add,coeff_C_mul,
    coeff_X,coeff_X_add_C_pow,Nat.choose,hc]

end J2.FourHundred.Axis
