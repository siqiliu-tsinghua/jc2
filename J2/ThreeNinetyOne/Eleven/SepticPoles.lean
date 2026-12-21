module

public import J2.ThreeNinetyOne.Eleven.SepticApply

/-! # A nonzero scale and the surviving ratios at exponent twenty-one -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Slice
variable {x : ℕ → ResidueField O} {C E W : ResidueField O}

theorem common (O : ValuationSubring K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ s t : K, ∃ U V : ResidueField O,
      Red O s U ∧ Red O t V ∧ s*a = t*b ∧ (U ≠ 0 ∨ V ≠ 0) := by
  rcases O.mem_or_inv_mem (b/a) with h|h
  · obtain ⟨S,hS⟩ := Red.exists_of_mem h
    exact ⟨b/a,1,S,1,hS,Red.one O,by rw [div_mul_cancel₀ _ ha,one_mul],Or.inr one_ne_zero⟩
  rw [inv_div] at h
  obtain ⟨T,hT⟩ := Red.exists_of_mem h
  exact ⟨1,a/b,1,T,Red.one O,hT,by rw [div_mul_cancel₀ _ hb,one_mul],Or.inl one_ne_zero⟩

theorem reciprocal (hc : c ∉ O) : Red O c⁻¹ 0 ∧ Red O (c⁻¹*c) 1 ∧ c⁻¹ ≠ 0 := by
  have h : c ≠ 0 := fun he => hc (he.symm ▸ O.zero_mem)
  exact ⟨Red.reciprocal hc,by rw [inv_mul_cancel₀ h]; exact Red.one _,inv_ne_zero h⟩

variable [CharP (ResidueField O) 7] [CharZero K]
namespace Setup

variable (y : Setup O h p q v z c e d x)
include y

theorem survive : (∀ i < 12, x i = 0) ∧ Red O c 0 := by
  have h₁ := Red.one O
  by_cases hc : c ∈ O
  · obtain ⟨C,hC⟩ := Red.exists_of_mem hc
    have hC' : Red O (1*c) C := by rwa [one_mul]
    by_cases he : e ∈ O
    · obtain ⟨E,hE⟩ := Red.exists_of_mem he
      have hE' : Red O (1*e) E := by rwa [one_mul]
      have ht := y.relations h₁ hC' h₁ hE' h₁ h₁ rfl
      obtain ⟨h₀,rfl⟩ := integral ht (y.extra hC hE) y.active
      exact ⟨h₀,hC⟩
    obtain ⟨he₀,he₁,_⟩ := reciprocal he
    have ht := y.relations h₁ hC' he₀ he₁ he₀ h₁ (by rw [one_mul,mul_one])
    by_cases h : C = 0
    · subst C
      exact ⟨second_zero ht,hC⟩
    exact (second_pole ht h y.active).elim
  obtain ⟨hc₀,hc₁,hcn⟩ := reciprocal hc
  by_cases he : e ∈ O
  · obtain ⟨E,hE⟩ := Red.exists_of_mem he
    have hE' : Red O (1*e) E := by rwa [one_mul]
    have ht := y.relations hc₀ hc₁ h₁ hE' h₁ hc₀ (by rw [one_mul,mul_one])
    exact (first_pole ht y.active).elim
  obtain ⟨he₀,he₁,hen⟩ := reciprocal he
  obtain ⟨s,t,S,T,hS,hT,hst,hn⟩ := common O hcn hen
  exact (double_pole (y.relations hc₀ hc₁ he₀ he₁ hS hT hst) hn y.active).elim

theorem unit : 5*x 12 ≠ 0 := by
  have h₅ : (5:ResidueField O) ≠ 0 := by
    intro he
    have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
    exact one_ne_zero (α:=ResidueField O) (by linear_combination 3*he-2*h₇)
  exact mul_ne_zero h₅ (y.active.nonzero y.survive.1)

theorem point_ne : p ≠ 0 := by
  intro hp
  exact y.unit (y.power.of_eq_zero (by simp [hp]))

theorem ramified : Red O (7/p^14) 3 := by
  refine y.seven.solve y.power y.unit ?_ ?_
  · field_simp [y.point_ne]
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  linear_combination 2*x 12*h₇

theorem next : ∃ Y, Red O (q/p^7) Y ∧ Y = 2+5*Y^2 ∧ Y+2 ≠ 0 := by
  let Y := (3*x 12+5*x 13)/(5*x 12)
  have hy : Red O (q/p^7) Y := y.mixed.divide y.power y.unit _
    (by field_simp [y.point_ne])
  have he : x 13 = 5*x 12 * Y^2 := y.square.eq (y.power.mul (hy.pow 2))
    (by field_simp [y.point_ne])
  have hf : 5*x 12*Y = 3*x 12+5*x 13 := mul_div_cancel₀ _ y.unit
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  have hg : Y = 2+5*Y^2 := by
    apply mul_left_cancel₀ y.unit
    linear_combination hf + 5*he - x 12*h₇
  refine ⟨Y,hy,hg,?_⟩
  intro h
  have he' : (1:ResidueField O) = 0 := by
    linear_combination 2*hg - 2*(1-5*(Y-2))*h + 7*h₇
  exact one_ne_zero he'

theorem slopes : Red O (v/p) 1 ∧ Red O (z/p^2) 0 := by
  have h₂ := (y.first (Red.one O) (C:=0) (by rw [one_mul]; exact y.survive.2)).1
  simp only [mul_one] at h₂
  have ha := h₂ 0 (by decide)
  have hb := h₂ 1 (by decide)
  have hc := h₂ 2 (by decide)
  simp only [Joint.lead2,Nat.cast_ofNat] at ha hb hc
  have hz := hc.mul (y.hp.pow 10)
  rw [zero_pow (by decide : 10 ≠ 0),mul_zero] at hz
  refine ⟨?_,hz.solve y.power y.unit (by field_simp [y.point_ne]) (mul_zero _)⟩
  have hh := (((((Red.ofNat O 2).mul hb).mul (y.hp.pow 11)).sub
    (((Red.ofNat O 3).mul ha).mul (y.hp.pow 12))).add ((Red.ofNat O 2).mul hz)).sub
    ((Red.ofNat O 4).mul y.power)
  have ht := (Red.ofNat O 3).mul y.power
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  have h₃ : (3:ResidueField O) ≠ 0 := by
    intro he
    exact one_ne_zero (α:=ResidueField O) (by linear_combination h₇-2*he)
  refine hh.solve ht (mul_ne_zero h₃ y.unit) ?_ ?_
  · field_simp [y.point_ne]
    ring
  rw [zero_pow (by decide : 11 ≠ 0),zero_pow (by decide : 12 ≠ 0)]
  linear_combination 5*x 12*h₇

end Setup

end Slice

end Septic

end J2.ThreeNinetyOne.Eleven
