module

public import J2.ThreeNinetyOne.Eleven.TangentDirection
public import J2.ThreeNinetyOne.Eleven.TangentCompare

/-! # Exclusion of the two exponents with sixth-power residual slope -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

namespace Tangent

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

local notation "L" => Good.linear

variable [CharZero K] [CharP (ResidueField O) 7] {small : Bool}

theorem normal (x : Lifted O f g h 1 v z F G H 1 1 2) (he : h.coeff 1 = 6)
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) small)) :
    ∃ c e, Normal O small h v z c e := by
  obtain ⟨-,-,c,hc,h₂⟩ := second_direction x hh
  obtain ⟨e,he',h₃⟩ := third_direction x hh
  refine ⟨c,e,x.unit,he,fun i hi => hh i hi,x.rv,x.rz,by simpa using hc,he',?_⟩
  intro i hi
  unfold rows
  split
  · rw [pow4_eq,x.fourth.coeff (by omega),coeff_eq_zero_of_natDegree_lt (by
      have := x.df
      omega)]
  split
  · rw [pow4_eq,conv_eq,← pow_succ,x.fifth.coeff (by omega),
      coeff_eq_zero_of_natDegree_lt (by have := x.dg; omega)]
  split
  · exact mean_eq x.unit x.center
  split
  · rw [h₂ _ (by omega)]
    push_cast
    ring
  rw [h₃ _ (by omega)]
  push_cast
  ring

theorem eliminate [IsAlgClosed K] (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^(if small then 3 else 17 : ℕ)) : False := by
  obtain ⟨f',g',h',v',z',hx,he⟩ := normalize_first x hf
  have hh := root_shape hx hf
  obtain ⟨v'',z'',hy⟩ := normalize_speed hx hh
  obtain ⟨c,e,hz⟩ := normal hy he hh
  exact hz.impossible

end Tangent

local notation "L" => Good.linear

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f g h w l t : K[X]} {β z J u v c d : K}

theorem Lifted.no_sixth {O : ValuationSubring K} [CharP (ResidueField O) 7]
    {F G H : Polynomial (ResidueField O)} {U V Z : ResidueField O}
    (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^3 ∨ F = L 1^17) : False := by
  rcases hf with hf|hf
  · exact Tangent.eliminate (small:=true) x hf
  exact Tangent.eliminate (small:=false) x hf

theorem Conditions.five {d₁ : K[X]} (x : Conditions f g h d₁ w l t β z J u v c d)
    (O : ValuationSubring K) [CharP (ResidueField O) 7] :
    ∃ f g h u v z F G H U V Z, Lifted O f g h u v z F G H U V Z ∧
      ((∃ i ∈ [7,11,13,21], F = L 1^(i:ℕ)) ∨ F = L 1^7*L (-2)^4) := by
  obtain ⟨f,g,h,u,v,z,F,G,H,U,V,Z,hx,ha⟩ := x.seven O
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,?_⟩
  rcases ha with ⟨i,hi,he⟩|he
  · have hh : i ≠ 3 ∧ i ≠ 17 := by
      constructor
      · rintro rfl
        exact hx.no_sixth (.inl he)
      rintro rfl
      exact hx.no_sixth (.inr he)
    exact .inl ⟨i,by simpa [hh.1,hh.2] using hi,he⟩
  exact .inr he

end J2.ThreeNinetyOne.Eleven
