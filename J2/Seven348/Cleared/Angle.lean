module

public import J2.Seven348.Cleared.Local

/-! # Angular values after dividing by powers of the node polynomial -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Cleared
open Polynomial Poles Residue
open scoped Classical

open TwoTwentyEight (Site weight_dvd)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R Z : Plane K}
    {f M B D E : K[X]} {J z r ε : K} {s : Finset K} {i j k n : ℕ}

open OneSixtyEight.Seven Check

structure Reading (ε m J b u v : K) : Prop where
  unit : m ≠ 0
  simple : ε ≠ 0
  angle : ∃ (d : K) (σ : ℕ → K), d ≠ 0 ∧ Frame σ ∧ value σ 257 = value σ 263 ∧
    ε*m^5*d^17*(value σ 101*value σ 197) = J ∧
    b = m*d^5*value σ 263 ∧ u = m*d^6*value σ 269 ∧ v = m*d^7*value σ 271

omit [IsAlgClosed K] in
theorem Reading.det {m b u v : K} (a : Reading ε m J b u v) : b*v-u*u ≠ 0 := by
  obtain ⟨d,σ,hd,h,_,_,rfl,rfl,rfl⟩ := a.angle
  have he : value σ 263*value σ 271 ≠ value σ 269*value σ 269 := h.det
  intro he'
  apply he
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 a.unit) (pow_ne_zero 12 hd))
  linear_combination he'

theorem Clearing.read (c : Clearing P Q Z s n) (h : Sites P Q R f J s M)
    (hB : coeffX Z 5 = nodes s^4*B) (hD : coeffX Z 6 = nodes s^2*D)
    (hE : coeffX Z 7 = E) (hz : z ∈ s) :
    Reading ((derivative (nodes s)).eval z) (M.eval z) J (B.eval z) (D.eval z) (E.eval z) := by
  let ε := (derivative (nodes s)).eval z
  have he : ε ≠ 0 := nodes_simple hz
  obtain ⟨d,σ,t⟩ := (c.site h hz rfl).normalize
  refine ⟨h.unit _ hz,he,ε^2*d,σ,mul_ne_zero (pow_ne_zero _ he) t.dn,t.frame,t.same,?_,?_,?_,?_⟩
  · rw [← t.constant]
    unfold ε
    ring
  · have he' := t.quotient 5 4 rfl
    rw [entry_scale,lead hz hB] at he'
    change (ε^7)⁻¹ * (ε^4*B.eval z) = ε^7*M.eval z*d^5*value σ 263 at he'
    field_simp at he'
    linear_combination he'
  · have he' := t.quotient 6 2 rfl
    rw [entry_scale,lead hz hD] at he'
    change (ε^7)⁻¹ * (ε^2*D.eval z) = ε^7*M.eval z*d^6*value σ 269 at he'
    field_simp at he'
    linear_combination he'
  have he' := t.quotient 7 0 rfl
  rw [entry_scale,lead hz (show coeffX Z 7 = nodes s^0*E by rw [hE,pow_zero,one_mul]),
    pow_zero,one_mul] at he'
  change (ε^7)⁻¹ * E.eval z = ε^7*M.eval z*d^7*value σ 271 at he'
  field_simp at he'
  linear_combination he'

end J2.Seven348.Cleared
