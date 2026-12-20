module

public import J2.Residue.SparseVariation
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # A fourth-power constraint on the orbit excludes a zero sum -/

public section
namespace J2.FourHundred.FifteenTwo

variable {K : Type*} [Field K] [CharZero K] {v u J w z : K}

theorem phase {S : Finset K} {W : K → K} (hz : 0 ∈ S) (h₀ : W 0 ≠ 0)
    (hm : ∀ t ∈ S, t ≠ 0 → 11^4*W t^4+64*W 0^4 = 0)
    (hs : ∑ t ∈ S, W t = 0) : False := by
  classical
  have hi : IsIntegral ℤ (∑ t ∈ S.erase 0, (-11/(2*W 0))*W t) := by
    refine IsIntegral.sum _ fun t ht => ?_
    obtain ⟨hn,ht⟩ := Finset.mem_erase.mp ht
    apply IsIntegral.of_pow (n:=4) (by decide)
    have he : ((-11/(2*W 0))*W t)^4 = ((-4 : ℤ) : K) := by
      push_cast
      field_simp
      linear_combination hm t ht hn
    rw [he]
    exact isIntegral_algebraMap
  rw [← Finset.mul_sum,Finset.sum_erase_eq_sub hz,hs] at hi
  have he : (-11/(2*W 0))*(0-W 0) = ((11/2 : ℚ) : K) := by push_cast; field_simp; ring
  rw [he,isIntegral_ratCast_iff] at hi
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [eq_div_iff (by decide)] at hn
  change (n:ℚ)*2 = 11 at hn
  have e : n*2 = 11 := by exact_mod_cast hn
  omega

theorem compare (h : 25*u^3*v^4 = J) (g : 25*(-64*u)^3*w^4 = J)
    (hu : u ≠ 0) (he : 11*z = -64*w) : 11^4*z^4+64*v^4 = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 3 hu)
  rw [mul_zero,← mul_pow,he]
  linear_combination 64/25*h - 64/25*g

end J2.FourHundred.FifteenTwo
