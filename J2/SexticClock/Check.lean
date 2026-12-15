module

public import J2.SexticClock.Determinants

/-! # Both determinants survive at each of the five possible reductions -/

@[expose] public section
noncomputable section
namespace J2.SexticClock
open Polynomial DoubleSeven LightEight

open DoubleSeven.Extra Good IsLocalRing

local instance : Fact (Nat.Prime 5189) := ⟨TwoTwentyEight.ClockSystem.split_prime⟩

set_option maxHeartbeats 1500000 in
private theorem checked : ∀ i, oddDet (markU i : Fp) ≠ 0 ∧ evenDet (markU i : Fp) ≠ 0 := by
  decide +kernel

private theorem survives (L : Type*) [Field L] [CharP L 5189] (i : Fin 5) :
    oddDet (markU i : L) ≠ 0 ∧ evenDet (markU i : L) ≠ 0 := by
  let φ := ZMod.castHom (dvd_refl 5189) L
  simpa only [odd_map,even_map,map_natCast,map_zero] using
    And.intro (φ.injective.ne (checked i).1) (φ.injective.ne (checked i).2)

variable {K : Type*} [Field K] {D : ValuationSubring K} [CharP (ResidueField D) 5189]
    {i : Fin 5} {x : K} {A B : K[X]}

theorem incompatible [CharZero K] (o : Normal x A B) (t : Red D x (markU i)) : False := by
  obtain ⟨a,b,c,d,e,f,g,h,r⟩ := to_equations o
  obtain ⟨v,hv,hr⟩ := t
  obtain ⟨hp,hq⟩ := survives (ResidueField D) i
  rcases r.eliminate.zero with p|q
  · have h : Red D (oddDet x) (oddDet (markU i)) :=
      ⟨oddDet v,(odd_map D.subtype _).trans (congrArg oddDet hv),
        (odd_map (residue D) _).trans (congrArg oddDet hr)⟩
    exact h.ne hp p
  have h : Red D (evenDet x) (evenDet (markU i)) :=
    ⟨evenDet v,(even_map D.subtype _).trans (congrArg evenDet hv),
      (even_map (residue D) _).trans (congrArg evenDet hr)⟩
  exact h.ne hq q

end J2.SexticClock
