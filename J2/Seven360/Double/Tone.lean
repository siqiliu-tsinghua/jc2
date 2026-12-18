module

public import J2.Seven360.Double.Clear

/-! # Four leading coefficients at each center -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Check OneSixtyEight.Seven TwoTwentyEight.Angular

def marks (h r : K) : Prop :=
  ∃ σ : ℕ → K, Frame σ ∧ value σ 257 = value σ 263 ∧
    h = value σ 269/value σ 257 ∧ r = value σ 271/value σ 257

structure Tone (v : ℕ → K) : Prop where
  nz : v 0 ≠ 0
  higher : ∃ d h r : K, d ≠ 0 ∧ marks h r ∧ v 1 = v 0*d ∧
    v 2 = v 0*d^2*h ∧ v 3 = v 0*d^3*r

def signal (s : Finset K) (Z : Plane K) (z : K) (i : ℕ) :=
  entry (center z Z) (4+i) (6-2*i) / (derivative (nodes s)).eval z^(7-2*i)

omit [CharZero K] [IsAlgClosed K] in
theorem measure (hz : z ∈ s) (hi : i ≤ 3)
    (he : coeffX Z (4+i) = nodes s^(6-2*i)*B) :
    B.eval z = (derivative (nodes s)).eval z * signal s Z z i := by
  unfold signal
  rw [Seven348.Cleared.lead hz he,show 7-2*i = 6-2*i+1 by omega,pow_succ]
  have hn := nodes_simple hz
  field_simp

theorem tone (c : Grid P Q Z s) (h : Sites 20 P Q f J s M) (hz : z ∈ s) :
    Tone (signal s Z z) := by
  let ε := (derivative (nodes s)).eval z
  have he : ε ≠ 0 := nodes_simple hz
  obtain ⟨d,σ,t⟩ := (c.site h hz rfl).normalize
  let α := ε^7*M.eval z*d^4
  have hα : α ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ he) (h.unit _ hz))
    (pow_ne_zero _ t.dn)
  have hv (i : ℕ) (hi : i ≤ 3) :
      signal s Z z i = α*(ε^2*d)^i*value σ (label (32+(4+i))) := by
    have hh := t.quotient (4+i) (6-2*i) (by omega)
    rw [entry_scale] at hh
    change (ε^7)⁻¹*entry (center z Z) (4+i) (6-2*i) = ε^7*M.eval z*d^(4+i)*_ at hh
    change entry (center z Z) (4+i) (6-2*i) / ε^(7-2*i) = _
    field_simp at hh
    rw [div_eq_iff (pow_ne_zero _ he),hh,pow_add,mul_pow,← pow_mul]
    unfold α
    have hp : ε^(2*i)*ε^(7-2*i) = ε^7 := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
    linear_combination -(ε^7*M.eval z*d^4*d^i*value σ (label (32+(4+i))))*hp
  have h₀ : signal s Z z 0 = α*(ε^2*d)^0*value σ 257 := hv 0 (by decide)
  have h₁ : signal s Z z 1 = α*(ε^2*d)^1*value σ 263 := hv 1 (by decide)
  have h₂ : signal s Z z 2 = α*(ε^2*d)^2*value σ 269 := hv 2 (by decide)
  have h₃ : signal s Z z 3 = α*(ε^2*d)^3*value σ 271 := hv 3 (by decide)
  rw [pow_zero,mul_one] at h₀
  have hn : value σ 257 ≠ 0 := t.frame.fourth
  refine ⟨h₀.trans_ne (mul_ne_zero hα hn),ε^2*d,_,_,mul_ne_zero (pow_ne_zero 2 he) t.dn,
    ⟨σ,t.frame,t.same,rfl,rfl⟩,?_,?_,?_⟩
  · rw [h₀,h₁,t.same];ring
  · rw [h₀,h₂];field_simp
  rw [h₀,h₃];field_simp

end Double

end J2.Seven360
