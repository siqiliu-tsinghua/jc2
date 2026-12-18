module

public import J2.Seven360.Cubic.Clear
public import J2.SevenPair.Site

/-! # Reading the first three angular layers -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {v c γ u o : ℕ} {G : Plane K}


open SevenPair TwoTwentyEight Moment

variable {D₀ E₀ A₀ B₀ : Plane K}

open OneSixtyFive.Seven Check

theorem OpenRows.site (c : OpenRows P Q A₀ B₀)
    (h : Twins P Q f J n) (d : PairFactor f M 7 l) (e : EndPoint z ε) :
    ∃ v σ, Site (center z P) (center z Q) (atPoint z ε A₀) (atPoint z ε B₀) (ε*M.eval z) v J σ := by
  have hn : ε*M.eval z ≠ 0 := by
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using d.left
    simpa using d.right
  have hh (k : ℕ) (R : Plane K) (hr : border R = f^k) :
      entry (center z R) 0 (7*k) = (ε*M.eval z)^k := by
    have hf : coeffX R 0 = TwoTwentyEight.span K^(7*k)*M^k := by
      rw [show coeffX R 0 = border R from by ext; rw [coeffX_coeff,border_coeff]; rfl,hr,
        d.factor,mul_pow,pow_mul]
    rw [e.value hf,Polynomial.eval_pow,pow_mul,e.seven,mul_pow]
  have t := h.tie e
  have ht := c.local_bounds h e
  let l := ε*M.eval z
  obtain ⟨v,hv,he⟩ := OneSixtyFive.Seven.normalize l⁻¹ (entry (center z P) 2 16)
  have r := record t (at_bound (k := 26) ht.1 ε) (at_bound (k := 40) ht.2 ε) l⁻¹ v
  have h₁ (i j : ℕ) (hi : i < 6) (hj : 6 ≤ j) (hu : 5*i+2*j ≤ 98) :
      entry (center z P^2) i (j-6) = entry (center z Q*atPoint z ε A₀) i j := by
    rw [← map_pow]
    exact at_quotient (k := 84) e c.divA (by rw [map_pow]; exact t.first.pow 2) hi hj hu
  have h₂ (i j : ℕ) (hi : i < 9) (hj : 6 ≤ j) (hu : 5*i+2*j ≤ 84) :
      entry (center z Q) i (j-6) = entry (center z P*atPoint z ε B₀) i j :=
    at_quotient (k := 70) e c.divB t.second hi hj hu
  refine ⟨v,_,hn,hv,r,⟨SevenPair.solution r.p r.q r.a r.b h₁ h₂ (h.centered z),?_,?_,?_,
    last r.p r.q (h.centered z) h.jn (inv_ne_zero hn) hv⟩,SevenPair.source r.p r.q (h.centered z)⟩
  · rw [r.p.read 0 21 (by decide) (by decide),hh 3 P h.first,pow_zero,mul_one,← mul_pow,
      show l⁻¹*(ε*M.eval z) = 1 from inv_mul_cancel₀ hn,one_pow]
  · rw [r.q.read 0 35 (by decide) (by decide),hh 5 Q h.second,pow_zero,mul_one,← mul_pow,
      show l⁻¹*(ε*M.eval z) = 1 from inv_mul_cancel₀ hn,one_pow]
  · rw [r.p.read 2 16 (by decide) (by decide)]
    exact he

end Cubic

end J2.Seven360
