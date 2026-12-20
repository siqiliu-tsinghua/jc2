module

public import J2.Fourteen392.Conflict
public import J2.Good.Closed

/-! # 排除 392–395 次表中的十二重点 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}


theorem Twelve.false (h : Twelve P Q f J) : False := by
  obtain ⟨O,hO⟩ := Good.over_prime K (p := 29) (by decide)
  let : IsAlgClosed (IsLocalRing.ResidueField O) := Good.closed_residue O
  obtain ⟨V,Y,R,j,hc,hp⟩ := h.paired O
  exact Place.chord_false hc (hp.imp And.right And.right)

theorem _root_.J2.ThreeNinetyFive.track12
    (g : Routed P Q H z 3 4 84 14 84 14 7 1 14 6 12 ⟨84,7,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h,hz,_⟩ := input g (i := 63) (by decide)
  obtain ⟨_,_,_,_,ht⟩ := h.twelve hz
  exact ht.false

end J2.Fourteen392
