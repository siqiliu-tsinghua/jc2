module

public import J2.ThreeNinetyOne.Eleven.SepticBlockEnd
public import J2.ThreeNinetyOne.Eleven.SingleThree

/-! # The twenty-first power is impossible in degree 390 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

local notation "L" => Good.linear

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f g h w l t : K[X]} {β z J u v c d : K}

theorem Lifted.no_twenty_one {O : ValuationSubring K} [CharP (ResidueField O) 7]
    {F G H : Polynomial (ResidueField O)} {U V Z : ResidueField O}
    (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^21) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,y⟩ := Septic.deep x hf
  exact y.impossible

theorem Conditions.two_shapes {d₁ : K[X]} (x : Conditions f g h d₁ w l t β z J u v c d)
    (O : ValuationSubring K) [CharP (ResidueField O) 7] :
    ∃ f g h u v z F G H U V Z, Lifted O f g h u v z F G H U V Z ∧
      ∃ i ∈ [7,13], F = L 1^(i:ℕ) := by
  obtain ⟨f,g,h,u,v,z,F,G,H,U,V,Z,hx,i,hi,he⟩ := x.three_shapes O
  have hn : i ≠ 21 := by
    rintro rfl
    exact hx.no_twenty_one he
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,i,by simpa [hn] using hi,he⟩

end J2.ThreeNinetyOne.Eleven
