module

public import J2.ThreeNinetyOne.Eleven.SepticTwo
import J2.ThreeNinetyOne.Eleven.ThirteenDualEnd

/-! # Only the seventh power remains on row eleven of degree 390 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

local notation "L" => Good.linear

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f g h w l t : K[X]} {β z J u v c d : K}

theorem Lifted.no_thirteen {O : ValuationSubring K} [CharP (ResidueField O) 7]
    {F G H : Polynomial (ResidueField O)} {U V Z : ResidueField O}
    (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^13) : False := by
  obtain ⟨_,_,_,_,_,_,_,y⟩ := Thirteen.setup x hf
  exact Thirteen.Dual.impossible y

theorem Conditions.one_shape {d₁ : K[X]} (x : Conditions f g h d₁ w l t β z J u v c d)
    (O : ValuationSubring K) [CharP (ResidueField O) 7] :
    ∃ f g h u v z F G H U V Z, Lifted O f g h u v z F G H U V Z ∧ F = L 1^7 := by
  obtain ⟨f,g,h,u,v,z,F,G,H,U,V,Z,hx,i,hi,he⟩ := x.two_shapes O
  have hn : i ≠ 13 := by
    rintro rfl
    exact hx.no_thirteen he
  have hi' : i = 7 := by simpa [hn] using hi
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,hi' ▸ he⟩

end J2.ThreeNinetyOne.Eleven
