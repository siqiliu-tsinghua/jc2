module

public import J2.Seven360.Fourth.PairAngles

/-! # The odd fifth numerator in the quadratic exterior -/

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


variable [CharZero K] {f₀ g₀ e c : K} {O E Y Z₀ : K[X]} {σ τ : ℕ → K}

def pairPoly (a : K) (O E : K[X]) :=
  X*O.comp (X^2-C a)+E.comp (X^2-C a)

theorem symmetric (p : Diagonal.Profile (z^2) b c f₀ g₀ O E Y Z₀) (hz : z ≠ 0)
    (x : Sample M A N H L z (z- -z) J d σ) (y : Sample M A N H L (-z) (-z-z) J e τ)
    (h₀ : A.eval z = A.eval (-z))
    (hN : N = C f₀*X+C g₀)
    (hH : H = pairPoly (z^2) O E) (hL : L = pairPoly (z^2) Y Z₀) : g₀ = 0 := by
  obtain ⟨hn,_,hx,ha⟩ := x.scale
  obtain ⟨hm,_,hy,hb⟩ := y.scale
  rw [← h₀] at hy hb
  simp only [hN,hH,hL,pairPoly,eval_add,eval_mul,eval_X,eval_C,eval_comp,eval_sub,eval_pow,
    neg_sq,sub_self,mul_neg,← neg_mul] at hn hm hx ha hy hb
  let l := g₀/f₀
  have hl : g₀ = l*f₀ := (div_mul_cancel₀ _ p.unit).symm
  have e₁ := congrArg (Polynomial.eval 0) (p.first hl)
  have e₂ := congrArg (Polynomial.eval 0) (p.second hl)
  simp only [eval_sub,eval_add,eval_mul,eval_X,eval_C,eval_pow,eval_zero,
    zero_add] at e₁ e₂
  have he : (z^2*f₀^2+g₀^2)*O.eval 0 = 2*f₀*g₀*E.eval 0 := by
    linear_combination f₀^2*e₁ + ((g₀+l*f₀)*O.eval 0-2*f₀*E.eval 0)*hl
  have he' : f₀^2*Z₀.eval 0-f₀*E.eval 0*O.eval 0-g₀*(f₀*Y.eval 0-(O.eval 0)^2) = 0 := by
    linear_combination f₀*e₂-(f₀*Y.eval 0-(O.eval 0)^2)*hl
  have h₁ := angle_same hn hm hx hy he
  have h₂ : ratio7 σ = ratio7 τ := by
    have hg := y.shape
    rw [← h₁] at hg
    linear_combination x.shape/13-hg/13
  rw [← h₁] at hy
  rw [← h₂] at hb
  exact angle_center hn hm hz p.unit x.delta hx hy ha hb he'

end Fourth

end J2.Seven360
