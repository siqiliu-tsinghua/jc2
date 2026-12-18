module

public import J2.Twenty345.Variation.Affine

/-! # Reducing all three tests after normalization at a place -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

open TwoFiftyFive.Triple ClockReduction
variable {ι K : Type*} [Field K] {s : Finset ι} {x y : ι → K} {m : ι → ℕ}
    {A B F H L G W : K[X]} {z a b c d : K}

theorem mute.affine (h : mute s x m A) (hs : Shape s m 5 0 5 6)
    (hxy : ∀ i ∈ s, x i = a+d*y i) (hd : d ≠ 0)
    (hw : W = C c*A.comp (C a+C d*X)) : mute s y m W := by
  have he (k : ℕ) : (part s x m k).comp (C a+C d*X) = C (d^num s m k)*part s y m k :=
    sites_affine _ _ _ _ _ (fun i hi => hxy i (mem_fibre.mp hi).1)
  have h₃ := he 3
  have h₁ := he 1
  have h₀ := he 0
  rw [hs.triples] at h₃
  rw [hs.singles] at h₁
  rw [hs.extra] at h₀
  apply Quiet.affine h (a := a) (d := d) (b := d^12) (c := c/(d^11))
    (fun i hi => hxy i (mem_fibre.mp hi).1) hd _ (pow_ne_zero _ hd)
  · exact high_comp (part_monic ..) ((part_degree ..).trans hs.triples) (part_monic ..)
      ((part_degree ..).trans hs.triples) hd h₃ h₁ h₀
  rw [hw,mul_comp,mul_comp,h₁,h₀,map_pow,map_pow]
  have hc : C (c/d^11)*C d^11 = C c := by
    rw [← map_pow,← map_mul,div_mul_cancel₀ _ (pow_ne_zero _ hd)]
  linear_combination -A.comp (C a+C d*X)*part s y m 1*part s y m 0*hc

variable {D E : Type*} [CommRing D] [CommRing E]

def testSum (s : Finset ι) (x : ι → D) (m : ι → ℕ) (A : D[X]) (j : ℕ) :=
  let q := part s x m
  let U := high (q 3) (q 1) (q 0)
  ∑ i ∈ fibre s m 3, (2*derivative U*X^j+3*U*derivative (X^j)).eval (x i)*
    (A*q 1*q 0).eval (x i)

theorem map_testSum (s : Finset ι) (x : ι → D) (m : ι → ℕ) (A : D[X]) (j : ℕ)
    (φ : D →+* E) :
    φ (testSum s x m A j) = testSum s (φ ∘ x) m (A.map φ) j := by
  simp only [testSum,map_sum,map_mul,← eval_map_apply,Polynomial.map_mul,Polynomial.map_add,
    Polynomial.map_ofNat,Polynomial.map_pow,map_X,← derivative_map,high,
    map_divByMonic φ (part_monic ..),part_map,Function.comp_apply]

theorem mute.reduce {F : Type*} [Field F] {w : ι → D} {U : D[X]}
    {φ : D →+* K} (h : mute s (φ ∘ w) m (U.map φ))
    (hi : Function.Injective φ) (ψ : D →+* F) : mute s (ψ ∘ w) m (U.map ψ) := by
  apply quiet_of_pow
  intro j hj
  change testSum s (ψ ∘ w) m (U.map ψ) j = 0
  rw [← map_testSum]
  refine (congrArg ψ ?_).trans (map_zero ψ)
  apply hi
  rw [map_testSum,map_zero]
  exact h (X^j) (by rw [natDegree_X_pow];exact hj)

end J2.Twenty345.Variation
