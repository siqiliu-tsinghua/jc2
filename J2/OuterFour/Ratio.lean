module

public import J2.OuterFour.Problem

/-! # A scale-invariant quartic for the second angular coefficient -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial

open Variation

variable {K : Type*} [Field K] {f u v h : K[X]} {z J r a b c d k w p e t l : K}

def quartic (w : K) := 750*w^4-440*w^3+435*w^2-120*w+48

def ratio (p e : K) := e/(3*p^2)

variable [CharZero K]

theorem ratio_mul (ha : FivePairs.AngleData p e d t) : ratio p e * (3*p^2) = e := by
  have hp : p ≠ 0 := by
    intro hz
    have := ha.project.1
    norm_num [FivePairs.base,hz] at this
  exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp))

theorem ratio_eq (ha : FivePairs.AngleData p e d t) : quartic (ratio p e) = 0 := by
  have he : 2*(2-p)*e = 9*(p-1) := by
    apply mul_left_cancel₀ ha.en
    linear_combination (p+1)*ha.sixth-6*ha.seventh
  have hb := ha.project.1
  unfold FivePairs.base at hb
  have hp : p ≠ 0 := by intro hz; norm_num [hz] at hb
  have hn : 2-p ≠ 0 := by
    intro hz
    rw [← sub_eq_zero.mp hz] at hb
    norm_num at hb
  let g := 2*(2-p)*p^2
  have hg : g ≠ 0 := by unfold g; exact mul_ne_zero (mul_ne_zero (by norm_num) hn) (pow_ne_zero 2 hp)
  have hl : g*ratio p e = 3*(p-1) := by
    unfold g
    linear_combination 2*(2-p)/3*ratio_mul ha + he/3
  apply mul_left_cancel₀ (pow_ne_zero 4 hg)
  rw [mul_zero]
  calc
    _ = 750*(g*ratio p e)^4-440*(g*ratio p e)^3*g+435*(g*ratio p e)^2*g^2
        -120*(g*ratio p e)*g^3+48*g^4 := by unfold quartic; ring
    _ = 0 := by
      rw [hl]
      unfold g
      linear_combination 6*(16*p^8-32*p^7+30*p^6-80*p^5+220*p^4-120*p^3+135*p^2-330*p+225)*hb

theorem initial_second {V : Values K} {s : K} (h : Initial V s J p e d t l)
    (hl : l*p = k) : V 2 0 = 3*V 0 0*k^2*(1+ratio p e) := by
  rw [h.zero,h.two,← hl]
  linear_combination -s^3*l^2*ratio_mul h.data

end J2.OuterFour
