module

public import J2.ThreeNinetyOne.Eleven.ThirteenJetRead

/-! # A common valuation scale for the five amplitudes -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed
namespace Jet

variable {δ : K} {ξ : Point K} {η : Point (ResidueField O)}
    {γ : Mode} {x : ℕ → ResidueField O}

structure Control (O : ValuationSubring K) (ξ : Point K) (δ : K)
    (η : Point (ResidueField O)) : Prop where
  nz : δ ≠ 0
  small : Red O δ⁻¹ 0
  s : Red O (δ*ξ.s) η.s
  t : Red O (δ*ξ.t) η.t
  a : Red O (δ^2*ξ.a) η.a
  b : Red O (δ^2*ξ.b) η.b
  c : Red O (δ^2*ξ.c) η.c

def Vanish (η : Point (ResidueField O)) : Mode → Prop
  | .top => True
  | .square => η.s = 0 ∧ η.t = 0
  | .cube => η.s = 0 ∧ η.t = 0 ∧ η.b = 0

theorem early_zero (hv : Vanish (O:=O) η γ) (m : Mon) (hm : early γ m) : η.value m = 0 := by
  obtain ⟨s,t,a,b,c⟩ := m
  cases γ
  · contradiction
  · simp only [early,decide_eq_true_eq] at hm
    obtain ⟨h₁,h₂⟩ := hv
    rcases (show s ≠ 0 ∨ t ≠ 0 by omega) with h|h <;>
      simp [Point.value,h₁,h₂,zero_pow h]
  · simp only [early,decide_eq_true_eq] at hm
    obtain ⟨h₁,h₂,h₃⟩ := hv
    rcases (show s ≠ 0 ∨ t ≠ 0 ∨ b ≠ 0 by omega) with h|h|h <;>
      simp [Point.value,h₁,h₂,h₃,zero_pow h]

namespace Control

variable (y : Control O ξ δ η)

include y

theorem lower (h : Red O (δ^j*a) A) (hi : i < j) : Red O (δ^i*a) 0 := by
  have ht : δ^i = (δ⁻¹)^(j-i)*δ^j := by
    conv => rhs; rhs; rw [show j = j-i+i by omega,pow_add]
    rw [← mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ y.nz),one_mul]
  rw [ht,mul_assoc]
  simpa only [zero_pow (by omega : j-i ≠ 0),zero_mul] using (y.small.pow (j-i)).mul h

theorem monomial (m : Mon) : Red O (δ^weight m*ξ.value m) (η.value m) := by
  obtain ⟨s,t,a,b,c⟩ := m
  have he := ((((y.s.pow s).mul (y.t.pow t)).mul (y.a.pow a)).mul (y.b.pow b)).mul (y.c.pow c)
  convert he using 1
  simp only [weight,Point.value,pow_add,pow_mul,mul_pow]
  ring
  rfl

theorem small_all :
    Red O ξ.s 0 ∧ Red O ξ.t 0 ∧ Red O ξ.a 0 ∧ Red O ξ.b 0 ∧ Red O ξ.c 0 := by
  have h₁ {a : K} {A : ResidueField O} (h : Red O (δ*a) A) : Red O a 0 := by
    simpa only [inv_mul_cancel_left₀ y.nz,zero_mul] using y.small.mul h
  have h₂ {a : K} {A : ResidueField O} (h : Red O (δ^2*a) A) : Red O a 0 := by
    simpa only [pow_zero,one_mul] using y.lower h (by decide : 0 < 2)
  exact ⟨h₁ y.s,h₁ y.t,h₂ y.a,h₂ y.b,h₂ y.c⟩

theorem tiny (m : Mon) (hm : m ≠ 0) : Red O (ξ.value m) 0 := by
  have hp : 0 < weight m := by
    obtain ⟨s,t,a,b,c⟩ := m
    by_contra! h
    simp only [weight] at h
    exact hm (by rw [show s = 0 by omega,show t = 0 by omega,show a = 0 by omega,
      show b = 0 by omega,show c = 0 by omega]; rfl)
  simpa only [pow_zero,one_mul] using y.lower (y.monomial m) hp

end Control
end Jet

end Thirteen

end J2.ThreeNinetyOne.Eleven
