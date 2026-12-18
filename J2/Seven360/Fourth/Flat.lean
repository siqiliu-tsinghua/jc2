module

public import J2.Seven360.Fourth.Symmetric

/-! # The determinant jet after imposing the endpoint symmetry -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


variable {f₀ g₀ c : K} {O E Y Z₀ : K[X]}

def pairBase (z : K) : K[X] := X^2-C (z^2)

theorem base_pair (hz : z ≠ -z) : nodes ({z,-z} : Finset K) = pairBase z := by
  rw [pair hz,pairBase,map_neg,map_pow]
  ring

theorem flat (p : Diagonal.Profile (z^2) b c f₀ g₀ O E Y Z₀) (hz : z ≠ 0)
    (hg : g₀ = 0) (hN : N = C f₀*X+C g₀)
    (hH : H = pairPoly (z^2) O E) (hL : L = pairPoly (z^2) Y Z₀) :
    b = 0 ∧ ∃ d, determinant N H L + C (c*f₀^2)*pairBase z^4 = C d := by
  have hl : g₀ = 0*f₀ := by simp [hg]
  have he := p.first hl
  have hf := p.second hl
  have hn := p.unit
  simp only [zero_mul,mul_zero,
    map_zero,sub_zero] at he hf
  have hb := congrArg (Polynomial.eval (-(z^2))) he
  have hb' : b = 0 := by simpa [hz,hn] using hb
  have ho : O = 0 := by
    rw [hb',zero_mul,map_zero,zero_mul,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by
      intro e
      have hh := congrArg Polynomial.natDegree e
      rw [natDegree_add_C,natDegree_X,natDegree_zero] at hh
      contradiction)
  have ht : Z₀ = 0 := by
    rw [ho,mul_zero,sub_zero] at hf
    exact (mul_eq_zero.mp hf).resolve_left (C_ne_zero.mpr hn)
  have hs := p.final hg ho
  have hd := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hs)
  have hh := congrArg (fun t : K[X] => t.comp (pairBase z)) hd
  simp only [sub_comp,add_comp,mul_comp,X_comp,C_comp,pow_comp] at hh
  refine ⟨hb',((X+C (z^2))*Y*C f₀ + C (c*f₀^2)*X^4-E*E).coeff 0,?_⟩
  simp only [determinant,hN,hH,hL,hg,pairPoly,ho,ht,map_zero,zero_comp,
    add_zero,mul_zero,zero_add,pairBase]
  unfold pairBase at hh
  linear_combination hh

theorem flat_at (hd : determinant N H L+C c*pairBase z^4 = C d)
    (ha : (pairBase z).eval a = 0) :
    (determinant N H L).eval a = d ∧ (derivative (determinant N H L)).eval a = 0 := by
  have he := congrArg (Polynomial.eval a) hd
  have hh := congrArg (Polynomial.eval a) (congrArg derivative hd)
  exact ⟨by simpa [ha] using he,by simpa [derivative_mul,derivative_pow,ha] using hh⟩

end Fourth

end J2.Seven360
