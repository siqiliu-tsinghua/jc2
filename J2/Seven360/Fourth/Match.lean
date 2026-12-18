module

public import J2.Seven360.Fourth.Flat

/-! # Passing from the original rows to adjusted proper numerators -/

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


variable {σ : ℕ → K} {N' H' L' : K[X]}

structure Same (T N H L N' H' L' : K[X]) : Prop where
  first : T ∣ N-N'
  second : T ∣ H-H'
  third : T ∣ L-L'

theorem coincide (h : T ∣ A-B) (hz : T.eval z = 0) : A.eval z = B.eval z := by
  obtain ⟨P,hP⟩ := h
  exact sub_eq_zero.mp (by rw [← eval_sub,hP,eval_mul,hz,zero_mul])

theorem tangent_coincide (h : T^2 ∣ A-B) (hz : T.eval z = 0) :
    (derivative A).eval z = (derivative B).eval z := by
  obtain ⟨P,hP⟩ := h
  apply sub_eq_zero.mp
  rw [← eval_sub,← map_sub,hP]
  simp [derivative_mul,derivative_pow,hz]

theorem Same.less (h : Same (T^2) N H L N' H' L') : Same T N H L N' H' L' :=
  ⟨(dvd_pow_self T (by decide : 2 ≠ 0)).trans h.first,
   (dvd_pow_self T (by decide : 2 ≠ 0)).trans h.second,
   (dvd_pow_self T (by decide : 2 ≠ 0)).trans h.third⟩

theorem Sample.change (x : Sample M A N H L z ε J d σ)
    (h : Same T N H L N' H' L') (hz : T.eval z = 0) :
    Sample M A N' H' L' z ε J d σ := by
  refine ⟨x.unit,x.dn,x.frame,x.same,x.angular,x.base,?_,?_,?_⟩
  · rw [← coincide h.first hz,x.fifth]
  · rw [← coincide h.second hz,x.sixth]
  rw [← coincide h.third hz,x.seventh]

theorem Moves.change (r : Moves M A N H L z g u w)
    (h : Same (T^2) N H L N' H' L') (hz : T.eval z = 0) :
    Moves M A N' H' L' z g u w := by
  refine ⟨r.mother,?_,?_,?_⟩
  · rw [← tangent_coincide h.first hz,← coincide h.less.first hz,r.fifth]
  · rw [← tangent_coincide h.second hz,← coincide h.less.second hz,← coincide h.less.first hz,r.sixth]
  rw [← tangent_coincide h.third hz,← coincide h.less.third hz,← coincide h.less.second hz,r.seventh]

theorem base_zero (z : K) : (pairBase z).eval z = 0 := by simp [pairBase]
theorem base_neg (z : K) : (pairBase z).eval (-z) = 0 := by simp [pairBase]

variable [CharZero K] [IsAlgClosed K]

structure Interior (P Q : Plane K) (f M A N H L : K[X]) (J z : K) : Prop where
  distinct : z ≠ -z
  sites : Sites 20 P Q f J {z,-z} M
  origin : ∃ Z, Grid P Q Z {z,-z} ∧ Rows Z (nodes {z,-z}) A N H L

theorem Interior.data (t : Interior P Q f M A N H L J z) :
    (∃ d σ, Sample M A N H L z (z- -z) J d σ) ∧
    (∃ e τ, Sample M A N H L (-z) (-z-z) J e τ) ∧
    (∃ u w, Moves M A N H L z (z- -z)⁻¹ u w) ∧
    (∃ v y, Moves M A N H L (-z) (-z-z)⁻¹ v y) := by
  obtain ⟨Z,c,r⟩ := t.origin
  have x := endsite t.distinct
  have y := endsite t.distinct.symm
  rw [Finset.pair_comm] at y
  exact ⟨sample c t.sites (by simp) x.simple r,sample c t.sites (by simp) y.simple r,
    moves c t.sites x (by simp) r,moves c t.sites y (by simp) r⟩

end Fourth

end J2.Seven360
