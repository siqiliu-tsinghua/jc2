module

public import J2.ThreeNinetyOne.Eleven.SingleFlatTrack
public import J2.ThreeNinetyOne.Eleven.SingleFlatPair
public import J2.ThreeNinetyOne.Eleven.SingleFlatPlain

/-! # Exclusion of zero first velocity in the two simple-factor shapes -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7] {plain : Bool}

theorem no_flat (ha : Small O plain false) : False := by
  obtain ⟨h,u,z,y,hu,hz⟩ := ha
  let w := Flat.errors plain h z (Flat.point plain h u)
  obtain ⟨d,x,hr,i,hi,hx⟩ := nontrivial w (by decide : 0 < 53) rfl O
  have fr := Flat.frame y hu hr
  have ht := Flat.all y hz fr hr
  apply hx
  cases plain
  · exact Flat.Pair.trivial_kernel ht i hi
  exact Flat.Plain.trivial_kernel ht i hi

theorem two (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = shape (ResidueField O) plain) :
    Small O plain true ∨ Quadratic O plain :=
  (branches x hf).resolve_left no_flat

end Single

end J2.ThreeNinetyOne.Eleven
