module

public import J2.ThreeNinetyOne.Eleven.Direction
import J2.ThreeNinetyOne.Eleven.ThirteenOne
import J2.ThreeNinetyOne.Eleven.ShortFinish

/-! # Contradiction for the coupled system in residue characteristic seven -/

@[expose] public section
namespace J2.ThreeNinetyOne
open Polynomial Good IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f g h r w l t : K[X]} {β z J u v c d : K}

namespace Eleven

theorem Lifted.no_seven {O : ValuationSubring K} [CharP (ResidueField O) 7]
    {F G H : Polynomial (ResidueField O)} {U V Z : ResidueField O}
    (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = Good.linear 1^7) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pr⟩ := Short.profile x hf
  exact pr.impossible

theorem Conditions.impossible (x : Conditions f g h r w l t β z J u v c d) : False := by
  obtain ⟨O,hO⟩ := over_prime K (by decide : Nat.Prime 7)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,hf⟩ := x.one_shape O
  exact hx.no_seven hf

end Eleven

end J2.ThreeNinetyOne
