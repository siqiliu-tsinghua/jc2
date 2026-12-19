module

public import J2.Octuple380.Minors
public import J2.Good.Newton
public import J2.Good.Specialize

/-! # Weighted dilation of the three minors -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open Good GD

theorem scale_minors {x y z p q r e l : K} (h : minors x y z b p q r e l) (d : K) :
    minors (x*d^1) (y*d^2) (z*d^3) (b*d^19) (p*d^38) (q*d^39) (r*d^40)
      (e*d^20) (l*d^21) := by
  rcases h with ⟨h₁,h₂,h₃⟩
  unfold rowOne rowTwo at h₁
  unfold rowOne rowThree at h₂
  unfold rowTwo rowThree at h₃
  unfold minors rowOne rowTwo rowThree
  refine ⟨?_,?_,?_⟩
  · linear_combination d^40*h₁
  · linear_combination d^41*h₂
  linear_combination d^42*h₃

theorem Compatible.stretch (h : Compatible f U H) (d : K) :
    Compatible (Good.dilate d f) (Good.dilate d U) (Good.dilate d H) := by
  refine ⟨jet_dilate h.jet d,(dilate_degree ..).trans h.du,?_,?_,?_⟩
  · have hh : GD.radial (Good.dilate d f) = Good.dilate d (GD.radial f) := by
      simp only [GD.radial,derivative_dilate,map_mul,dilate_X]; ring
    rw [hh,← map_mul,← map_mul]
    exact Agree.of_coeff fun i hi => by rw [coeff_dilate,coeff_dilate,h.logarithm.coeff hi]
  · rw [coeff_dilate,coeff_dilate,← mul_assoc,h.mark]
  have ht : tail (Good.dilate d U) (Good.dilate d H) = Good.dilate d (tail U H) := by
    simp only [tail,map_sub,map_mul,map_pow,map_ofNat]
  simp only [ht,coeff_dilate]
  convert scale_minors h.vanish d using 1 <;> ring

theorem Compatible.change (h : Compatible f U H) (hh : Agree 41 I H) :
    Compatible f U I := by
  refine ⟨h.jet,h.du,((Agree.refl _).mul hh).trans h.logarithm,
    by rw [hh.coeff (by decide : 19 < 41),h.mark],?_⟩
  have ht : Agree 41 (tail U I) (tail U H) :=
    (Agree.refl _).sub ((Agree.refl _).mul hh)
  rw [ht.coeff (by decide : 38 < 41),ht.coeff (by decide : 39 < 41),
    ht.coeff (by decide : 40 < 41),hh.coeff (by decide : 20 < 41),hh.coeff (by decide : 21 < 41)]
  exact h.vanish

end J2.Octuple380
