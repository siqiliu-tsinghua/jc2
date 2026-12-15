module

public import J2.TripleTrace.Triple
public import J2.Residue.Paired
public import J2.Cluster.Normalized
public import J2.OneNinetyTwo.Satellite

/-! # Reading the two odd coefficients on the quadratic cover -/

@[expose] public section
noncomputable section
namespace J2.TripleTrace
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R U V T W : Plane K} {J u v w p q z : K}
    {f g : K[X]} {D c m n a b i j N : ℕ}

open Cluster

theorem half (ht : AtIndex P Q (m+m) N i v)
    (hm : 0 < m) (hd : (border P).natDegree = m+m)
    (hp : mirror P = P) (hq : mirror Q = Q) (hz : z ≠ 0)
    (ho : (border P).rootMultiplicity z = m)
    (hn : Even N) (hi : i < N) (he : Odd i) :
    ∃ a : K, Value (center z P) (center z Q) m N i a ∧ v = 2*a := by
  obtain ⟨B,R,t,rfl⟩ := ht
  obtain ⟨U,W,hU,hb,hw⟩ := t.mirror_value hm hd hp hq hz ho hn hi he
  exact ⟨_,hU.centered hm hb i,hw⟩

/-- The same involution acts on both residues. Their odd indices imply
that each whole value is twice the value at either member of the pair. -/
theorem halves (t : Tie P Q 3 4 6 1 2)
    (hd : (border (focus 1 2 18 P)).natDegree = 18)
    (hz : z ≠ 0) (ho : (border (focus 1 2 18 P)).rootMultiplicity z = 9)
    (hi : i+24 = 2*a+17) (hj : j+72 = 2*b+17)
    (hi' : Odd i) (hj' : Odd j) (hi'' : i < 200) (hj'' : j < 200)
    (hv : Value P Q 18 240 a v) (hw : Value P (Q^3) 18 240 b w) :
    ∃ p q : K,
      Value (center z (focus 1 2 18 P)) (center z (focus 1 2 24 Q)) 9 200 i p ∧
      Value (center z (focus 1 2 18 P)) ((center z (focus 1 2 24 Q))^3) 9 200 j q ∧
      v = 2*p ∧ w = 2*q := by
  have hp := mirror_even t.first (by decide) (by decide) (by decide)
  have hq := mirror_even t.second (by decide) (by decide) (by decide)
  have h₁ := hv.next (by decide) t.ap t.bp t.first t.second (j := i) (M := 200) hi (by decide)
  have h₂ := hw.next_power (by decide) t.ap t.bp t.second t.first (j := j) (M := 200) hj (by decide)
  obtain ⟨p,hp',hv'⟩ := half (m := 9) h₁ (by decide) hd hp hq hz ho (by decide) hi'' hi'
  obtain ⟨q,hq',hw'⟩ := half (m := 9) h₂ (by decide) hd hp
    (by rw [map_pow]; exact congrArg (·^3) hq) hz ho (by decide) hj'' hj'
  rw [map_pow] at hq'
  exact ⟨p,q,hp',hq',hv',hw'⟩

end J2.TripleTrace
