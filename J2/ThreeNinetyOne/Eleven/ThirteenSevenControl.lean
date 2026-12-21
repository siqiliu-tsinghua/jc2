module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenRead

/-! # Valuation bounds for the seven coordinates -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed
namespace Seven

variable {δ : K} {ξ : Point K} {η : Point (ResidueField O)}
    {γ : Mode} {x : ℕ → ResidueField O}

structure Control (O : ValuationSubring K) (ξ : Point K) (δ : K)
    (η : Point (ResidueField O)) : Prop where
  nz : δ ≠ 0
  small : Red O δ⁻¹ 0
  s : Red O (δ^3*ξ.s) η.s
  t : Red O (δ^3*ξ.t) η.t
  a : Red O (δ^4*ξ.a) η.a
  b : Red O (δ^5*ξ.b) η.b
  c : Red O (δ^6*ξ.c) η.c
  j : Red O (δ^6*ξ.j) η.j
  k : Red O (δ^6*ξ.k) η.k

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
  obtain ⟨s,t,a,b,c,u,v⟩ := m
  have he := ((((((y.s.pow s).mul (y.t.pow t)).mul (y.a.pow a)).mul (y.b.pow b)).mul (y.c.pow c)).mul (y.j.pow u)).mul (y.k.pow v)
  convert he using 1
  simp only [weight,Point.value,pow_add,pow_mul,mul_pow]
  ring
  rfl

theorem small_all :
    Red O ξ.s 0 ∧ Red O ξ.t 0 ∧ Red O ξ.a 0 ∧ Red O ξ.b 0 ∧ Red O ξ.c 0 ∧
      Red O ξ.j 0 ∧ Red O ξ.k 0 := by
  have he {a : K} {A : ResidueField O} {i : ℕ} (h : Red O (δ^i*a) A) (hi : 0 < i) :
      Red O a 0 := by
    simpa only [pow_zero,one_mul] using y.lower h hi
  exact ⟨he y.s (by decide),he y.t (by decide),he y.a (by decide),he y.b (by decide),
    he y.c (by decide),he y.j (by decide),he y.k (by decide)⟩

theorem tiny (m : Mon) (hm : index m ≠ 0) : Red O (ξ.value m) 0 := by
  have hp : 0 < weight m := by unfold weight; unfold index at hm; omega
  simpa only [pow_zero,one_mul] using y.lower (y.monomial m) hp

theorem frame [CharP (ResidueField O) 7] (hn : 0 < n)
    (hcap : γ ≤ 21) (h7 : Red O (δ^γ*7) (x 0)) :
    Frame γ O ξ (δ^γ) n x := by
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  refine ⟨?_,?_,?_,y.small_all⟩
  · rw [show (49:K) = 7*7 by norm_num,← mul_assoc]
    simpa only [Nat.cast_ofNat,h₇,mul_zero] using h7.mul (Red.ofNat O 7)
  · intro m hm
    rw [member,not_le] at hm
    exact y.lower (y.monomial m) (hcap.trans_lt hm)
  intro m _
  by_cases h0 : index m = 0
  · have hm : m = 0 := by
      obtain ⟨s,t,a,b,c,u,v⟩ := m
      simp only [index] at h0
      rw [show s = 0 by omega,show t = 0 by omega,show a = 0 by omega,show b = 0 by omega,
        show c = 0 by omega,show u = 0 by omega,show v = 0 by omega]; rfl
    subst m
    rw [coord,ite_eq_left h0,factor,ite_eq_right (show ¬ γ < weight 0 from Nat.not_lt_zero γ)]
    exact ⟨_,Packs.axis x hn,by simpa [Point.value] using h7⟩
  rw [coord,ite_eq_right h0]
  refine ⟨_,Packs.zero _ _,?_⟩
  unfold factor
  split
  next hh =>
    rw [Nat.cast_one,one_mul]
    exact y.lower (y.monomial m) hh
  next =>
    rw [Nat.cast_ofNat,← mul_assoc]
    simpa only [mul_zero] using h7.mul (y.tiny m h0)

end Control
end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
