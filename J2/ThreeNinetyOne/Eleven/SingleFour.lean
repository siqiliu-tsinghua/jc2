module

public import J2.ThreeNinetyOne.Eleven.SingleEqual
public import J2.ThreeNinetyOne.Eleven.SingleEvenTrack
public import J2.ThreeNinetyOne.Eleven.SingleEvenPairProof
public import J2.ThreeNinetyOne.Eleven.TangentEnd

/-! # Eliminating the last double root shape -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

theorem no_pair (ha : Small O false true) : False := by
  obtain ⟨h,u,z,y,hu,hz⟩ := ha
  let w := EvenPair.errors h z (EvenPair.point h u)
  obtain ⟨d,x,hr,i,hi,hx⟩ := nontrivial w (by decide : 0 < 53) rfl O
  have fr := EvenPair.frame y hu hr
  exact hx (EvenPair.trivial_kernel (EvenPair.window fr) (EvenPair.all y hz fr hr) i hi)

end Single

local notation "L" => Good.linear

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f g h w l t : K[X]} {β z J u v c d : K}

theorem Lifted.no_pair {O : ValuationSubring K} [CharP (ResidueField O) 7]
    {F G H : Polynomial (ResidueField O)} {U V Z : ResidueField O}
    (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^7*L (-2)^4) : False :=
  Single.no_pair (Single.equal (plain:=false) x hf)

theorem Conditions.four {d₁ : K[X]} (x : Conditions f g h d₁ w l t β z J u v c d)
    (O : ValuationSubring K) [CharP (ResidueField O) 7] :
    ∃ f g h u v z F G H U V Z, Lifted O f g h u v z F G H U V Z ∧
      ∃ i ∈ [7,11,13,21], F = L 1^(i:ℕ) := by
  obtain ⟨f,g,h,u,v,z,F,G,H,U,V,Z,hx,ha⟩ := x.five O
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,ha.resolve_right hx.no_pair⟩

end J2.ThreeNinetyOne.Eleven
