module

public import J2.Twenty345.Reverse.Read

/-! # An upper bound on the degree of every weighted moment with known end orders -/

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

def liftAt (j : ℕ) := reindex (K := K) (dir 2 3) ((j:ℤ)*3) 1

namespace Window
variable (g : Window P Q R f J 3)
include g

omit [CharZero K] [IsAlgClosed K] in
theorem outside_source : Source (exterior P) (outsideQ Q) 100 690 (-5) := by
  have hs : Source (invert 6 40 P) (invert 6 60 Q) 230 345 2 :=
    g.table.source g.source (by decide) (by decide) (by decide)
  obtain ⟨hw,he⟩ := Residue.tilt g.table.first g.level (b := 2) (a := 3) (u := 9) (by decide)
  have hs' := hs.change (by decide) (by decide : 9*40 ≤ 2*230) hw
  rw [he] at hs'
  exact hs'

omit [IsAlgClosed K] in
theorem margin (ho : Pair (exterior P) o)
    (hj : j ≤ 39) (hg : Level (dir 2 3) G j)
    (hd : x K^n ∣ o.endAt (liftAt j G)) (hd' : x K^n ∣ o.other.endAt (liftAt j G))
    (hn : (g.moment G).coeff i ≠ 0) : 2*i+n ≤ 8+3*j := by
  obtain ⟨S,t,he⟩ := g.table_mul hg
  rw [he] at hn
  have hi := (le_natDegree_of_ne_zero hn).trans (reflect_entry t (k := 126+6*j) (by omega)).1
  obtain ⟨d,hf⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (by omega : 9*j ≤ 2*d+9*(40-1))
  have ht := t.tilt (a := 3) (b := 2) (u := 9) g.level (by decide) (9*j+(l+n+800))
  rw [g.table.tilt_product (b := 2) (a := 3) (u := 9) (level_six hg) hg (by decide)] at ht
  obtain ⟨W,hW,hW'⟩ := ht.unpad
  rw [slice_coeff] at hn
  have hv : AtIndex (exterior P) (liftAt j G*outsideQ Q) 40 (l+n+800) l (entry S i (40-1)) := by
    refine ⟨_,_,hW,?_⟩
    rw [← entry_pad W l (40-1) (9*j),← hW',show l+9*j = 2*d+9*(40-1) by omega,
      entry_zoom _ (by decide : 0 < 2), t.reverse_entry (i := i) (by omega)]
  have := both g.outside_source ho hd hd' hv hn (by omega) (by omega)
  omega

end Window

end J2.Twenty345.Reverse
