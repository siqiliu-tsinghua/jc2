module

public import J2.Seven360.Fourth.Rows
public import J2.Seven360.Fourth.Clock.End

/-! # Angular data for each of the four principal parts -/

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


open Check OneSixtyEight.Seven

variable {σ τ : ℕ → K}

structure Sample (M A N H L : K[X]) (z ε J d : K) (σ : ℕ → K) : Prop where
  unit : M.eval z ≠ 0
  dn : d ≠ 0
  frame : Frame σ
  same : value σ 257 = value σ 263
  angular : ε*(M.eval z)^5*d^17*(value σ 101*value σ 197) = J
  base : A.eval z = M.eval z*d^4*value σ 257
  fifth : N.eval z = M.eval z*d^5*value σ 257
  sixth : H.eval z = M.eval z*d^6*value σ 269
  seventh : L.eval z = M.eval z*d^7*value σ 271

theorem sample [CharZero K] [IsAlgClosed K] (t : Grid P Q Z s) (h : Sites n P Q f J s M)
    (hz : z ∈ s) (he : (derivative (nodes s)).eval z = ε) (r : Rows Z (nodes s) A N H L) :
    ∃ d σ, Sample M A N H L z ε J d σ := by
  have he' := he ▸ nodes_simple hz
  have a := t.site h hz he.symm
  obtain ⟨d,σ,v⟩ := a.normalize
  refine ⟨ε^2*d,σ,h.unit _ hz,mul_ne_zero (pow_ne_zero _ he') v.dn,v.frame,v.same,?_,?_,?_,?_,?_⟩
  · rw [← v.constant];ring
  · have hh := v.quotient 4 6 rfl
    rw [show label (32+4) = 257 by rfl] at hh
    rw [entry_scale,Seven348.Cleared.lead hz r.lead,he] at hh
    field_simp at hh
    linear_combination hh
  · have hh := v.quotient 5 4 rfl
    rw [show label (32+5) = 263 by rfl] at hh
    rw [entry_scale,Seven348.Cleared.lead hz r.first,he] at hh
    rw [v.same]
    field_simp at hh
    linear_combination hh
  · have hh := v.quotient 6 2 rfl
    rw [show label (32+6) = 269 by rfl] at hh
    rw [entry_scale,Seven348.Cleared.lead hz r.second,he] at hh
    field_simp at hh
    linear_combination hh
  have hh := v.quotient 7 0 rfl
  rw [show label (32+7) = 271 by rfl] at hh
  rw [entry_scale,Seven348.Cleared.lead hz (show coeffX Z 7 = nodes s^0*L by rw [pow_zero,one_mul,r.third]),
    pow_zero,one_mul] at hh
  field_simp at hh
  linear_combination hh

end Fourth

end J2.Seven360
