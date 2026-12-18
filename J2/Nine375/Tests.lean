module

public import J2.Poles.Return
public import J2.TwoTwentyFour.Second
public import J2.Residue.WeightedKill
public import J2.Path.SingleOrbit
public import J2.Cover.Full
public import J2.Cover.Orbit
public import J2.Sixfold.Shift
public import J2.Cluster.Unique

/-! # Six tests at an isolated ninefold point after a linear shear -/

@[expose] public section
noncomputable section
namespace J2.Nine375
open Polynomial Residue Poles
open scoped Classical

open Cluster
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V W G : Plane K} {z a b v J : K} {f L : K[X]} {i p w N : ℕ}

open TwoTwentyFour.Second

structure Tests (P Q : Plane K) : Prop where
  first : Value P Q 36 800 17 0
  second : Value P Q 36 800 18 0
  pair : Value (P^2) (y K*Q^2) 72 800 33 0
  cube : Value (P^3) (y K^2*Q^3) 108 800 49 0
  fourth : Value (P^4) (y K^2*Q^4) 144 800 64 0
  fifth : Value (P^5) (y K^2*Q^5) 180 800 79 0

theorem diagonal (h : Data 4 5 15 4 15 1 P Q R f J) (hk : f.rootMultiplicity z = 9)
    (hn : z ≠ 0) (h₀ : 0 < f.rootMultiplicity 0)
    (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 3) (a : K)
    (hp : 0 < p) (hp' : p ≤ 5) (hi : p*15+w+1 < i) (hi' : i ≤ p*15+4) :
    let S := subst (x K) (shiftY 1 a)
    Value ((S (center z P))^p) (y K^w*(S (center z Q))^p) (p*4*9) 800 i 0 := by
  obtain ⟨W,ht,he⟩ := Data.diagonal_test (h.table.monic.pow p) (by omega)
    (level_pow h.table.first p) (level_pow h.table.second p)
    (G := (linear z a)^w) (k := w) (by simpa using (linear_bound z a).pow w)
    (N := 800) (i := i) (by omega)
  have hb : border (P^p) = f^(p*4) := by rw [map_pow,h.first,← pow_mul,mul_comm 4]
  rw [← mul_assoc] at ht he
  have hv := ht.rational_isolate (r := p*4) (m := 15) (i := i) hb h.monic h.degree
    ((rootMultiplicity_pos h.monic.ne_zero).mp h₀) (by omega) hn hk (by decide) (by omega)
    (((h.source.power p).denominator hp).multiply ((linear z a)^w)) (by
      intro t htz _
      have hm := Nat.mul_le_mul_left (p*4) (hl t htz)
      have hq := mul_le_mul_of_nonneg_right
        (show (↑(p*(4*15):ℕ):ℤ)+i-↑(5*15*p:ℕ) ≤ 4 by omega)
        (Int.natCast_nonneg (p*4*f.rootMultiplicity t))
      constructor <;> omega)
  rw [he] at hv
  have hs := hv.shift (by omega) (by decide : 0 < 1) a
  have he' : subst (x K) (shiftY 1 a) (center z (linear z a)) = y K := by
    simp [center,linear,shiftY]
  simpa only [map_pow,map_mul,he'] using hs

theorem tests (h : Data 4 5 15 4 15 1 P Q R f J) (hk : f.rootMultiplicity z = 9)
    (hn : z ≠ 0) (h₀ : 0 < f.rootMultiplicity 0)
    (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 3) (a : K) :
    Tests (subst (x K) (shiftY 1 a) (center z P))
      (subst (x K) (shiftY 1 a) (center z Q)) := by
  have e := fun {p w i : ℕ} => diagonal h hk hn h₀ hl a (p := p) (w := w) (i := i)
  exact ⟨by simpa using e (p := 1) (w := 0) (i := 17) (by decide) (by decide) (by decide) (by decide),
    by simpa using e (p := 1) (w := 0) (i := 18) (by decide) (by decide) (by decide) (by decide),
    by simpa using e (p := 2) (w := 1) (i := 33) (by decide) (by decide) (by decide) (by decide),
    e (by decide : 0 < 3) (by decide) (by decide) (by decide),
    e (by decide : 0 < 4) (by decide) (by decide) (by decide),
    e (by decide : 0 < 5) (by decide) (by decide) (by decide)⟩

end J2.Nine375
