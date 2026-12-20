module

public import J2.FourHundred.AxisHoles

/-! # Determining the cubic part and the two linear remainders -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial GD

variable {K : Type*} [Field K] {s : Law K} {p q w v f g r t u : K[X]}
    {m n i j k : ℕ} {a b c d e : K}

structure Params (K : Type*) where
  a : K
  b : K
  l : K
  m : K
  r : K
  t : K

structure Fits (D : Params K) (p : K[X]) : Prop where
  deg : p.natDegree ≤ 9
  c0 : p.coeff 0 = 1
  c1 : p.coeff 1 = 0
  c2 : p.coeff 2 = 3*D.a
  c3 : p.coeff 3 = 3*D.b
  c4 : p.coeff 4 = 3*D.a^2
  c5 : p.coeff 5 = 6*D.a*D.b+D.l
  c6 : p.coeff 6 = D.a^3+3*D.b^2+D.m
  c7 : p.coeff 7 = 3*D.a^2*D.b+D.a*D.l
  c8 : p.coeff 8 = 3*D.a*D.b^2+D.a*D.m+D.b*D.l+D.r
  c9 : p.coeff 9 = D.b^3+D.b*D.m+D.t

namespace Series
variable (h : Series s p q w v f)
include h

theorem power (i : ℕ) : Jet i 3 24 p (w^i) := by
  refine ⟨by decide,h.first,by simp [h.root.value],?_⟩
  rw [← pow_mul,mul_comm i,pow_mul]
  exact h.cubic.pow i

variable [CharZero K]

theorem fourth (ha : p.coeff 2 = 3*a) : p.coeff 4 = 3*a^2 := by
  have h₂ := h.root.recurrence 2 (by decide)
  have h₄ := h.root.recurrence 4 (by decide)
  norm_num [Finset.sum_range_succ,h.absent,ha,coeff_zero_eq_eval_zero,h.root.value,
    h.one_gap] at h₂ h₄
  linear_combination -h₄/4 + a*h₂/2

theorem seventh (ha : p.coeff 2 = 3*a) (hb : p.coeff 3 = 3*b)
    (hl : p.coeff 5 = 6*a*b+c) :
    p.coeff 7 = 3*a^2*b+a*c := by
  have hj := h.power 2
  have h₁ := hj.recurrence 1 (by decide)
  have h₂ := hj.recurrence 2 (by decide)
  have h₃ := hj.recurrence 3 (by decide)
  have h₄ := hj.recurrence 4 (by decide)
  have h₅ := hj.recurrence 5 (by decide)
  have h₇ := hj.recurrence 7 (by decide)
  norm_num [Finset.sum_range_succ,h.absent,ha,hb,h.fourth ha,hl,
    coeff_zero_eq_eval_zero,h.root.value,h.two_gap] at h₁ h₂ h₃ h₄ h₅ h₇
  have e₁ : (w^2).coeff 1 = 0 := h₁
  have e₂ : (w^2).coeff 2 = 2*a := by linear_combination h₂/6
  rw [e₁] at h₃
  have e₃ : (w^2).coeff 3 = 2*b := by linear_combination h₃/9
  rw [e₁,e₂] at h₄
  have e₄ : (w^2).coeff 4 = a^2 := by linear_combination h₄/12
  rw [e₁,e₃] at h₅
  have e₅ : (w^2).coeff 5 = 2*a*b+2*c/3 := by linear_combination h₅/15
  rw [e₁,e₂,e₃,e₄,e₅] at h₇
  linear_combination -h₇/14

theorem fits : ∃ D, Fits D p := by
  let a := p.coeff 2/3
  let b := p.coeff 3/3
  let l := p.coeff 5-6*a*b
  let m := p.coeff 6-(a^3+3*b^2)
  have ha : p.coeff 2 = 3*a := by unfold a; ring
  have hb : p.coeff 3 = 3*b := by unfold b; ring
  have hl : p.coeff 5 = 6*a*b+l := by unfold l; ring
  refine ⟨⟨a,b,l,m,p.coeff 8-(3*a*b^2+a*m+b*l),p.coeff 9-(b^3+b*m)⟩,
    h.dp,by rw [coeff_zero_eq_eval_zero,h.first],h.absent,ha,hb,h.fourth ha,hl,?_,
    h.seventh ha hb hl,?_,?_⟩ <;> dsimp [m] <;> ring

end Series

end J2.FourHundred.Axis
