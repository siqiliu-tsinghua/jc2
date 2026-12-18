module

public import J2.Seven360.Fourth.Close
public import J2.Seven360.Fourth.Diagonal.Gather

/-! # The inner contribution for a weighted numerator -/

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


theorem base_monic (z : K) : (pairBase z).Monic :=
  monic_X_pow_sub_C _ (by decide)

theorem base_degree (z : K) : (pairBase z).natDegree = 2 := by
  rw [pairBase,natDegree_sub_C,natDegree_X_pow]

theorem base_count (z : K) (m : ℕ) : (pairBase z^m).natDegree = 2*m := by
  rw [natDegree_pow,base_degree,Nat.mul_comm]

def measure (Z : Plane K) (z : K) (W : Plane K) (i : ℕ) :=
  Diagonal.read (pairBase z^7) (coeffX (W*Z) i)

theorem measure_vanish {W : Plane K} (h : pairBase z^7 ∣ coeffX (W*Z) i) :
    measure Z z W i = 0 := Diagonal.read_zero ((base_monic _).pow _) h

theorem measure_at [CharZero K] [IsAlgClosed K] {W : Plane K}
    (t : Interior P Q f M A N H L J z)
    (c : Grid P Q Z {z,-z}) (hi : i < 8)
    (hw : AtIndex P (W*Q) 40 100 i a) : measure Z z W i = a := by
  have h := t.sites
  have hs : 7*({z,-z} : Finset K).card = 13+1 := by simp [t.distinct]
  obtain ⟨T,U,V,p⟩ := Moment.preparation (by rw [h.first]; exact h.monic.pow 2)
    (show (border P).natDegree = 2*20 by rw [h.first,natDegree_pow,h.degree]) (by decide)
    (by decide : 0 < 100)
  have he : x K^8 ∣ Seven348.Cleared.den {z,-z}*(W*Q)-P*(W*Z) := by
    rw [mul_left_comm (Seven348.Cleared.den _),mul_left_comm P,← mul_sub]
    exact dvd_mul_of_dvd_right c.relation _
  obtain ⟨G,R,h₁,h₂,h₃⟩ := p.proper_at (by decide) (den_monic hs)
    (h.prepared p (by decide) W) he hw hi (by decide)
  rw [coeffX_sub,Seven348.Cleared.den,coeffX_vertical_mul,base_pair t.distinct] at h₃
  rw [measure,Diagonal.read,Diagonal.mod_unique ((base_monic _).pow _) (R := G)
    (by rw [base_count];omega) (show pairBase z^7 ∣ coeffX (W*Z) i - G from
      ⟨coeffX R i,by linear_combination -h₃⟩),base_count]
  exact h₂

theorem weighted_read {B : K[X]} (h : coeffX Z i = pairBase z^k*B) (hk : k+n = 7)
    (hn : 0 < n) (j : ℕ) :
    measure Z z (y K^j) i = Diagonal.read (pairBase z^n) (X^j*B) := by
  rw [measure,← vertical_X,← map_pow,coeffX_vertical_mul,h,mul_left_comm (X^j),
    ← hk,pow_add]
  exact Diagonal.read_mul ((base_monic z).pow _) (by rw [base_count];omega) ((base_monic z).pow _) _

end Fourth

end J2.Seven360
