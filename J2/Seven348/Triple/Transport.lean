module

public import J2.Seven348.Triple.Projective
public import J2.Seven348.Triple.Projection

/-! # Reduction of the transport equations by triangular substitution -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

open Good IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K} {z g h k u w a b d e : K}
    {M D B T U : K[X]} {y i j l v t r p q ξ : ResidueField A}
    {N S Y W Z : Polynomial (ResidueField A)}

theorem velocity_red (hD : RedPoly A D Y) (hz : Red A z y) (hg : Red A g i)
    (ha : Red A a r) :
    Red A (velocity D z g a) (velocity Y y i r) :=
  (hD.deriv.eval hz).add ((ha.mul hg).mul (hD.eval hz))

theorem bend_red (hD : RedPoly A D Y) (hz : Red A z y) (hg : Red A g i) (hh : Red A h j)
    (ha : Red A a r) (hb : Red A b p) :
    Red A (bend D z g h a b) (bend Y y i j r p) :=
  (((taylor_red hD hz).coeff 2).add ((ha.mul hg).mul (hD.deriv.eval hz))).add
    (((ha.mul hh).add (hb.mul (hg.pow 2))).mul (hD.eval hz))

theorem number_ne {n : ℕ} [n.AtLeastTwo] {F : Type*} [Field F] [CharP F 17]
    (hn : ¬17 ∣ n) : (ofNat(n):F) ≠ 0 := by
  rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 17]; exact hn

theorem Dynamics.reduce [CharP (ResidueField A) 17]
    (f : Dynamics M D B z g h k u w a b)
    (hM : RedPoly A M N) (hD : RedPoly A D Y) (hB : RedPoly A B Z)
    (hz : Red A z y) (hg : Red A g i) (hh : Red A h j) (hk : Red A k l)
    (hn : N.eval y ≠ 0) :
    ∃ u w a b, Dynamics N Y Z y i j l u w a b := by
  have m₀ := hM.eval hz
  have d₀ := hD.eval hz
  have b₀ := hB.eval hz
  have two := Red.ofNat A 2
  have m₁ := velocity_red hM hz hg (Red.ofNat A 7)
  have d₁ := velocity_red hD hz hg (Red.ofNat A 5)
  have b₁ := velocity_red hB hz hg (Red.ofNat A 3).neg
  have m₂ := bend_red hM hz hg hh (Red.ofNat A 7) (Red.ofNat A 21)
  have d₂ := bend_red hD hz hg hh (Red.ofNat A 5) (Red.ofNat A 10)
  have b₂ := bend_red hB hz hg hh (Red.ofNat A 3).neg (Red.ofNat A 6)
  have hw := (two.mul m₁).divide ((Red.ofNat A 13).mul m₀)
    (mul_ne_zero (number_ne (by decide)) hn) w (by rw [f.g₀]; ring)
  have hu := ((two.mul d₁).sub (((Red.ofNat A 9).mul hw).mul d₀)).divide
    ((Red.ofNat A 28).mul m₀) (mul_ne_zero (number_ne (by decide)) hn) u (by rw [f.g₁]; ring)
  have hb := (m₂.sub (((Red.ofNat A 4).mul hw).mul m₁)).divide
    ((Red.ofNat A 3).mul m₀) (mul_ne_zero (number_ne (by decide)) hn) b (by rw [f.h₀]; ring)
  have ha := (((d₂.sub (((Red.ofNat A 8).mul hu).mul m₁)).sub
    (((Red.ofNat A 3).mul hw).mul d₁)).sub ((two.mul hb).mul d₀)).divide
    ((Red.ofNat A 20).mul m₀) (mul_ne_zero (number_ne (by decide)) hn) a (by rw [f.h₁]; ring)
  refine ⟨_,_,_,_,(two.mul m₁).eq (((Red.ofNat A 13).mul hw).mul m₀) f.g₀,
    (two.mul d₁).eq ((((Red.ofNat A 28).mul hu).mul m₀).add (((Red.ofNat A 9).mul hw).mul d₀)) f.g₁,
    (two.mul b₁).eq (((two.neg.mul hu).mul hk).sub (((Red.ofNat A 7).mul hw).mul b₀)) f.g₅,
    m₂.eq ((((Red.ofNat A 4).mul hw).mul m₁).add (((Red.ofNat A 3).mul hb).mul m₀)) f.h₀,
    d₂.eq ((((((Red.ofNat A 8).mul hu).mul m₁).add (((Red.ofNat A 3).mul hw).mul d₁)).add
      (((Red.ofNat A 20).mul ha).mul m₀)).add ((two.mul hb).mul d₀)) f.h₁,
    b₂.eq (((hw.neg.mul b₁).sub ((two.mul ha).mul hk)).sub ((two.mul hb).mul b₀)) f.h₅⟩

end J2.Seven348.Triple
