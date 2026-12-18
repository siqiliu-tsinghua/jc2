module

public import J2.Twenty345.Reverse.Tip
public import J2.Residue.WeightedKill
public import J2.Trace.Residue

/-! # The unscaled residue of a moving test polynomial -/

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

namespace Window
variable (g : Window P Q R f J 3)

def base : Trace.Base K := ⟨P,40,by decide,g.table.monic⟩
def moment : Plane K →+ K[X] where
  toFun W := g.base.res (W*Q)
  map_zero' := by rw [zero_mul];exact g.base.res_zero (dvd_zero _)
  map_add' U V := by rw [add_mul,g.base.res_add]

omit [CharZero K] [IsAlgClosed K]
theorem read (W : Plane K) (N : ℕ) : Hankel.Read P (W*Q) P 40 N (g.moment W) :=
  ⟨_,whole g.table.monic (g.base.low _) (g.base.dvd _) N,rfl⟩

theorem moment_of (t : Residue.Table P (G*Q) S 40 j 6) :
    g.moment G = slice S (40-1) := by
  obtain ⟨L,_,he⟩ := t.div
  exact g.base.res_of t.low ⟨L,by rw [he,add_sub_cancel_right];rfl⟩

theorem powers (ht : Moments P Q T) (j : ℕ) : g.moment (y K^j) = forward T 40 j :=
  g.moment_of (ht j)

theorem along_mul (A : K[X]) (W : Plane K) : g.moment (along A*W) = A*g.moment W := by
  change g.base.res (along A*W*Q) = _
  rw [mul_assoc,g.base.res_along]
  rfl

theorem constant_mul (z : K) (W : Plane K) : g.moment (MvPolynomial.C z*W) = C z*g.moment W := by
  rw [← along_C,g.along_mul]

theorem level_six (hg : Level (dir 2 3) G j) : Level (dir 1 6) G j := by
  intro d hd
  have := hg d hd
  rw [wt_dir,dir_one] at this ⊢
  omega

theorem table_mul (hg : Level (dir 2 3) G j) :
    ∃ S, Residue.Table P (G*Q) S 40 (j+60) 6 ∧ g.moment G = slice S (40-1) := by
  have hw : Level (dir 1 (↑(6:ℕ))) G j := level_six hg
  obtain ⟨S,t⟩ := Residue.table g.table.monic (by decide) (by decide : 0 < 6)
    g.table.first (n := j+60) (by
      rw [Nat.cast_add,add_mul]; exact hw.mul g.table.second)
  exact ⟨_,t,g.moment_of t⟩
end Window

end J2.Twenty345.Reverse
