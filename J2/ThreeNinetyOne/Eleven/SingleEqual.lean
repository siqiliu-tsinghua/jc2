module

public import J2.ThreeNinetyOne.Eleven.SingleNoFlat
public import J2.ThreeNinetyOne.Eleven.SingleQuadTrack
public import J2.ThreeNinetyOne.Eleven.SingleQuadPair
public import J2.ThreeNinetyOne.Eleven.SingleQuadPlain

/-! # Only equal residual velocities can remain at the simple factor -/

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

theorem no_quadratic (ha : Quadratic O plain) : False := by
  obtain ⟨h,v,z,Z,y,hv,hz,he⟩ := ha
  let w := Quad.errors plain h v (Quad.point plain h)
  obtain ⟨d,x,hr,i,hi,hx⟩ := nontrivial w (by decide : 0 < 50) rfl O
  have fr := Quad.frame y hr
  have ht := Quad.all y hv hz fr hr
  apply hx
  cases plain
  · exact Quad.Pair.trivial_kernel ht he i hi
  exact Quad.Plain.trivial_kernel ht he i hi

theorem equal (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = shape (ResidueField O) plain) : Small O plain true :=
  (two x hf).resolve_right no_quadratic

end Single

end J2.ThreeNinetyOne.Eleven
