module

import J2.Good.Closed
public import J2.ThreeNinetyOne.Eleven.Rescale
public import J2.ThreeNinetyOne.Eleven.Negative98
public import J2.ThreeNinetyOne.Eleven.Remnant

/-! # Seven pure powers and one residual contact -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h r s t w l : K[X]} {u v z a b c d β J : K}
    {F G H : Polynomial (ResidueField O)} {U V Z A : ResidueField O}


variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

theorem Lifted.no_square (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^2) : False := by
  obtain ⟨r,s,j,hr,hj⟩ := x.second
  exact DoubleMinus.no_square (hf ▸ x.small : RedPoly O f (L 1^2)) x.root x.unit x.df x.dg
    x.fourth x.fifth x.ru x.rv x.rz x.active (x.center.reduce x.root x.unit x.ru x.rv x.rz) hr hj

theorem Conditions.eight {d₁ : K[X]} (x : Conditions f g h d₁ w l t β z J u v c d)
    (O : ValuationSubring K) [CharP (ResidueField O) 7] :
    ∃ f g h u v z F G H U V Z, Lifted O f g h u v z F G H U V Z ∧
      ((∃ i ∈ [3,7,11,13,17,21,22], F = L 1^(i:ℕ)) ∨ F = L 1^7*L (-2)^4) := by
  obtain ⟨F,G,l,H,U,V,Z,m,he,hd,f,g,h,u,v,z,e⟩ := x.lift O
  let := Good.closed_residue O
  obtain ⟨A,hA,hf⟩ := m.remnant he hd
  obtain ⟨a,ha⟩ := residue_surjective A⁻¹
  have er := e.scale (show Red O (O.subtype a) A⁻¹ from ⟨_,rfl,ha⟩) (inv_ne_zero hA)
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,er,?_⟩
  have hl (b : ResidueField O) : Good.dilate A⁻¹ (L (b*A)) = L b := by
    rw [linear,linear,map_add,map_one,map_mul,dilate_X,dilate_C,← mul_assoc,← map_mul,
      mul_assoc,mul_inv_cancel₀ hA,mul_one]
  have hu := hl 1
  rw [one_mul] at hu
  rcases hf with ⟨i,hi,rfl⟩|rfl
  · rw [map_pow,hu]
    rcases List.mem_cons.mp hi with hi|hi
    · subst i
      exact False.elim (er.no_square (by rw [map_pow,hu]))
    exact Or.inl ⟨i,hi,rfl⟩
  rw [map_mul,map_pow,map_pow,hu,hl]
  exact Or.inr rfl

end J2.ThreeNinetyOne.Eleven
