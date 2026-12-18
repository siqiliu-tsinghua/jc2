module

public import J2.Twenty345.Balance.Panel

/-! # Pairings of the monic quartic with the first six powers of the center -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R B U V : Plane K} {J z w : K} {f A D : K[X]} {T : ℕ → Plane K}
    {i j n k d N : ℕ} {M : ℕ → K[X]} {I H : Fin 3 → ℕ} {c : ℤ}
variable {o : Bud K} {G H' S : Plane K} {v t : K}
open MvPolynomial renaming C → mc
variable {a b u p q r : K} {F W L : K[X]} {α : K → K}
variable {g : Window P Q R f J 3} {l : K}

namespace Panel
variable (h : Panel g o t b p q l)
include h

theorem plain (j : ℕ) (hj : j ≤ 5) :
    g.mean (o.Z^j) = if j = 3 then 1 else if j = 5 then 2*o.poly t else 0 := by
  by_cases hj' : j = 5
  · rw [hj',g.fifthZ o t,h.fifth,zero_add]; norm_num
  rw [g.Z₀ h.pair j (by omega),ite_eq_right hj']

theorem quartic (j : ℕ) (hj : j ≤ 5) :
    g.mean (o.Z^j*quart o t b) = if j = 4 then C p else if j = 5 then C q else 0 := by
  rw [g.by_quart,h.plain j hj]
  have h₂ := g.vanishQ h.pair t (k := 2) (by decide)
  have h₃ := g.vanishQ h.pair t (k := 3) (by decide)
  have h₀ := g.fall o t 0 2
  have h₁ := g.fall o t 1 2
  have h₄ := g.fall o t 0 3
  have h₅ := g.fall o t 1 3
  simp only [Nat.reduceAdd,pow_zero,pow_one,one_mul,h₂,h₃,h.A4,h.B3,h.B4,h.fifth,
    mul_zero,add_zero] at h₀ h₁ h₄ h₅
  have he := g.fall o t 2 2
  have hf := g.fall o t 3 2
  simp only [Nat.reduceAdd,h₄,h₅,h₀,h₁] at he hf
  interval_cases j <;> norm_num [h₂,h₃,h₀,h₁,h.fifth,he,hf]
  ring

theorem against4 : g.Against o (quart o t b) 4 := by
  intro j hj
  rw [h.quartic j (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem against5 (hu : q = u*p) : g.Against o (quint o t b p u) 5 := by
  intro j hj
  rw [g.by_quint,h.quartic _ (by omega),h.quartic _ (by omega),h.plain _ (by omega)]
  interval_cases j <;> norm_num [hu]

end Panel

end J2.Twenty345.Reverse
