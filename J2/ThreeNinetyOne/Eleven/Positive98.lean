module

public import J2.ThreeNinetyOne.Eleven.Eight
public import J2.ThreeNinetyOne.Eleven.ProjectiveRank

/-! # Excluding the positive double jump -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}


open IsLocalRing

variable [CharZero K] [IsAlgClosed K]

theorem Lifted.no_positive {O : ValuationSubring K} [CharP (ResidueField O) 7]
    {F G H : Polynomial (ResidueField O)} {U V Z : ResidueField O}
    (x : Lifted O f g h u v z F G H U V Z) (hf : F = L 1^22) : False := by
  obtain ⟨f',g',h',v',z',p,q,hx,hy⟩ := DoublePlus.normal x hf
  obtain ⟨B,D,hn,hs⟩ := DoublePlus.projective_system hx hy
  exact DoublePlus.projective_rank hn hs

theorem Conditions.seven {d₁ : K[X]} (x : Conditions f g h d₁ w l t β z J u v c d)
    (O : ValuationSubring K) [CharP (ResidueField O) 7] :
    ∃ f g h u v z F G H U V Z, Lifted O f g h u v z F G H U V Z ∧
      ((∃ i ∈ [3,7,11,13,17,21], F = L 1^(i:ℕ)) ∨ F = L 1^7*L (-2)^4) := by
  obtain ⟨f,g,h,u,v,z,F,G,H,U,V,Z,hx,ha⟩ := x.eight O
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,?_⟩
  rcases ha with ⟨i,hi,he⟩|he
  · change i ∈ [3,7,11,13,17,21] ++ [22] at hi
    rcases List.mem_append.mp hi with hi|hi
    · exact .inl ⟨i,hi,he⟩
    rw [List.mem_singleton.mp hi] at he
    exact False.elim (hx.no_positive he)
  exact .inr he

end J2.ThreeNinetyOne.Eleven
