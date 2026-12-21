module

public import J2.ThreeNinetyOne.Eleven.SingleFour
public import J2.ThreeNinetyOne.Eleven.SingleEvenPlainTrack
public import J2.ThreeNinetyOne.Eleven.SingleEvenPlainProof

/-! # Eliminating the residual eleventh power -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

theorem no_eleven (ha : Small O true true) : False := by
  obtain ⟨h,u,z,y,hu,hz⟩ := ha
  let w := EvenPlain.errors h z (EvenPlain.point h u)
  obtain ⟨d,x,hr,i,hi,hx⟩ := nontrivial w (by decide : 0 < 54) rfl O
  have fr := EvenPlain.frame y hu hr
  exact hx (EvenPlain.trivial_kernel (EvenPlain.window fr) (EvenPlain.all y hz fr hr) i hi)

end Single

local notation "L" => Good.linear

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f g h w l t : K[X]} {β z J u v c d : K}

theorem Lifted.no_eleven {O : ValuationSubring K} [CharP (ResidueField O) 7]
    {F G H : Polynomial (ResidueField O)} {U V Z : ResidueField O}
    (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^11) : False :=
  Single.no_eleven (Single.equal (plain:=true) x hf)

theorem Conditions.three_shapes {d₁ : K[X]} (x : Conditions f g h d₁ w l t β z J u v c d)
    (O : ValuationSubring K) [CharP (ResidueField O) 7] :
    ∃ f g h u v z F G H U V Z, Lifted O f g h u v z F G H U V Z ∧
      ∃ i ∈ [7,13,21], F = L 1^(i:ℕ) := by
  obtain ⟨f,g,h,u,v,z,F,G,H,U,V,Z,hx,i,hi,he⟩ := x.four O
  have hn : i ≠ 11 := by
    rintro rfl
    exact hx.no_eleven he
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,i,by simpa [hn] using hi,he⟩

end J2.ThreeNinetyOne.Eleven
