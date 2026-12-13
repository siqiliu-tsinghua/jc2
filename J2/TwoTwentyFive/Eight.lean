module

public import J2.Residue.SingleFace
public import J2.Eightfold.Mark
public import J2.Path.OtherCenters

/-! # Three horizontal partitions with the same eightfold centre -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive
open Polynomial Poles Residue

open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

/-- In this row the total mass alone would still permit an extra centre of
multiplicity 16, 17 or 18. Such a centre would need its own admissible route. -/
theorem eight (h : Branch P Q H z 75 2 3 42 15 3 1 3 2 8)
    (hc : Centered P Q 2 3 60 15 42)
    (hs : (sites (remaining 225 227) 2 3 60 15).all (fun t => decide (18 < t.2.endpoint)) = true) :
    False := by
  obtain ⟨T,ht⟩ := hc.toNormal.horizontal_data
  have hm := Eightfold.mark h (by decide) (by decide) (by decide +kernel)
  have hl : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ 15 := by
    intro t hn
    by_contra! hg
    obtain ⟨_,_,_,_,_,_,_,_,_,path,_,he,hm⟩ :=
      ht.site hg (lo := 225) (hi := 227) (by decide) (by decide)
    have hp : 18 < path.endpoint := of_decide_eq_true (List.all_eq_true.mp hs _ hm)
    have hh := Cover.two_orders ht.ne hn
    rw [ht.order_zero hc,ht.degree] at hh
    omega
  apply h.single_face ht hl (by decide) (show 3 < 30 by decide)
    (e := 6) rfl (w := 4) (by decide) (by decide) (by decide)
  intro U V L W J hf hw hl
  exact ⟨fun _ hj => Eightfold.earlier hf hm hw hj,Eightfold.third hf hm hw hl⟩

end J2.TwoTwentyFive
