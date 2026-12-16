module

public import J2.PureSevens.Prime
public import J2.Poles.Cancel

/-! # From the clock coefficients to a contradiction for opposite residues -/

@[expose] public section
noncomputable section
namespace J2.PureSevens
open Polynomial Check OneSixtyEight.Seven

variable {K : Type*} [Field K] [CharZero K]
  {a b c d e u v w r s t z J x y p q : K}

structure Conditions (a b d e : K) : Prop where
  first : -13*d-18*e+17*(a+b) = 0
  second : 31*d*e-4*d*(a+b)+e*(a+b)-34*(a*b) = 0
  third : -14*d*e*(a+b)+21*d*(a*b)+16*e*(a*b) = 0

theorem normalized (h : Conditions (d*a) (d*b) d (d*e)) (hd : d ≠ 0) :
    node (a+b) = 0 ∧ a*b = productAt (a+b) := by
  apply And.symm
  apply roots (e := e)
  · apply mul_left_cancel₀ hd
    linear_combination h.first
  · apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination h.second
  apply mul_left_cancel₀ (pow_ne_zero 3 hd)
  linear_combination h.third

theorem constraint (h : Conditions a b d e) (hd : d ≠ 0)
    (hx : x = r*a^3*(a-d)) (hy : y = r*b^3*(b-d)) :
    ∃ z, target z = 0 ∧ x^3*y^3*z = (x^3)^2+(y^3)^2 := by
  have scale (t : K) : ∃ p, t = d*p := ⟨t/d,(mul_div_cancel₀ t hd).symm⟩
  obtain ⟨p,rfl⟩ := scale a
  obtain ⟨q,rfl⟩ := scale b
  obtain ⟨w,rfl⟩ := scale e
  obtain ⟨hn,ht⟩ := normalized h hd
  refine ⟨trace₃ (p+q),equation hn,?_⟩
  rw [show x = r*d^4*light p by rw [hx]; unfold light; ring,
      show y = r*d^4*light q by rw [hy]; unfold light; ring]
  linear_combination (r*d^4)^6*positions hn ht

theorem no_cancel {σ τ : ℕ → K} (hj : J ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (ht : target z = 0)
    (hz : a^3*b^3*z = (a^3)^2+(b^3)^2)
    (hs : Frame σ) (hs' : value σ 257 = value σ 263)
    (ht' : Frame τ) (ht'' : value τ 257 = value τ 263)
    (h₁ : v^17*a^3*(value σ 101*value σ 197)^4 = J^4*value σ 257^17)
    (h₂ : (-v)^17*(-b)^3*(value τ 101*value τ 197)^4 = J^4*value τ 257^17) :
    False := by
  have hv : v ≠ 0 := by
    have h₄ : value σ 257 ≠ 0 := hs.fourth
    intro hv
    simp [hv,hj,h₄] at h₁
  apply distinct (pow_ne_zero 3 ha) (pow_ne_zero 3 hb) hz ht hs hs' ht' ht''
  apply mul_left_cancel₀ (pow_ne_zero 17 hv)
  unfold cross
  linear_combination value τ 257^17*h₁-value σ 257^17*h₂

end J2.PureSevens
