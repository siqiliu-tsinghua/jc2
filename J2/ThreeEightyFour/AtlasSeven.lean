module

public import J2.ThreeEightyFour.AtlasVanish
public import J2.ThreeEightyFour.Atlas.Twenty.Restore
public import J2.ThreeEightyFour.Atlas.Twenty.Isolate0
public import J2.ThreeEightyFour.Atlas.Twenty.Isolate1
public import J2.ThreeEightyFour.Atlas.Twenty.Isolate2
public import J2.ThreeEightyFour.Atlas.Twenty.Isolate3

/-! # Elimination of the seventh-order angular system -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Check.Box

variable {K : Type*} [Field K] {A B T D E F G N P : K[X]} {J L u a c : K} {p q n : ℕ}

namespace Twenty

theorem impossible [CharP K 43] [Infinite K] (h : Candidate 7 K) : False := by
  obtain ⟨k,u,y,b,r,A,D,L,f,U,V,Z,w,P,T,F,m,hm,ha,h⟩ := h
  have root : Reads k equation 0 := by
    rw [← map_zero (C : K →+* K[X])]
    exact Reads.of_series (e := env k u y b) rfl (representation m hm).1
  obtain ⟨rfl,rfl⟩ := restore m hm
  have c₀ := sq_eq_zero_iff.mp (isolate0 k root h)
  have c₁ := sq_eq_zero_iff.mp (isolate1 k root h)
  have c₂ := sq_eq_zero_iff.mp (isolate2 k root h)
  have hp : P = 0 := by
    have e := as_sum_range_C_mul_X_pow' P (show P.natDegree < 3 from Nat.lt_succ_of_le h.dp)
    simpa [Finset.sum_range_succ,c₀,c₁,c₂] using e
  apply h.vanish (p := 43) (by decide) (by decide) ha hp _ (isolate3 k root h)
  intro i hi
  rw [show i = 0 by omega,h.t₀]

end Twenty

theorem seven [CharZero K] [IsAlgClosed K] (h : System 7 A B T D E F G a c L u J) : False := by
  obtain ⟨O,hp,ht⟩ := h.candidate (by decide) (by decide : Nat.Prime 43) (by decide) (by decide)
  have := Good.closed_residue O
  exact Twenty.impossible ht

end J2.ThreeEightyFour.Atlas
