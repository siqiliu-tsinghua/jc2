module

public import J2.ThreeEightyFour.AtlasVanish
public import J2.ThreeEightyFour.AtlasCubic
public import J2.ThreeEightyFour.Atlas.Seventeen.Restore
public import J2.ThreeEightyFour.Atlas.Seventeen.Isolate7
public import J2.ThreeEightyFour.Atlas.Seventeen.Isolate8
public import J2.ThreeEightyFour.Atlas.Seventeen.Isolate9

/-! # Elimination of the sixth-order angular system -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Check.Box

variable {K : Type*} [Field K] {A B T D E F G N P : K[X]} {J L u a c : K} {p q n : ℕ}

namespace Seventeen

theorem impossible [CharP K 43] [Infinite K] (h : Candidate 6 K) : False := by
  obtain ⟨k,u,y,b,r,A,D,L,f,U,V,Z,w,P,T,F,m,hm,ha,h⟩ := h
  have root : Reads k equation 0 := by
    rw [← map_zero (C : K →+* K[X])]
    exact Reads.of_series (e := env k u y b) rfl (representation m hm ha).1
  obtain ⟨rfl,rfl⟩ := restore m hm ha
  have c₃ := cubic k root h
  have c₀ : P.coeff 0 = 0 := by simpa [c₃] using isolate0 k root h
  have c₁ : P.coeff 1 = 0 := by simpa [c₃] using isolate2 k root h
  have c₂ : P.coeff 2 = 0 := by simpa [c₃] using isolate5 k root h
  have hp : P = 0 := by
    have e := as_sum_range_C_mul_X_pow' P (show P.natDegree < 4 from Nat.lt_succ_of_le h.dp)
    simpa [Finset.sum_range_succ,c₀,c₁,c₂,c₃] using e
  apply h.vanish (p := 43) (by decide) (by decide) ha hp _ (isolate9 k root h hp)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact h.t₀
  · exact isolate7 k root h hp
  · exact isolate8 k root h hp

end Seventeen

theorem six [CharZero K] [IsAlgClosed K] (h : System 6 A B T D E F G a c L u J) : False := by
  obtain ⟨O,hp,ht⟩ := h.candidate (by decide) (by decide : Nat.Prime 43) (by decide) (by decide)
  have := Good.closed_residue O
  exact Seventeen.impossible ht

end J2.ThreeEightyFour.Atlas
