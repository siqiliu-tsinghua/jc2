module

public import J2.TripleSeven.Eliminate
public import J2.Check.Monic

/-! # Two irreducibility certificates and the chosen primes over 73 -/

@[expose] public section
noncomputable section
namespace J2.TripleSeven
open Polynomial Good IsLocalRing Check.Packed

set_option maxRecDepth 4096

namespace Septic

def terms : List ℤ := [-73360357904925000,2053240936740000,-24457784699250,160596158625,-627201225,1455300,-1855]

theorem irreducible : Irreducible (monicVal (X : ℤ[X]) terms) := by
  obtain ⟨hm,hd⟩ := monic_degree terms
  apply irreducible_of_no_fixed (by decide : Nat.Prime 31) hm (by rw [hd]; decide)
  intro K _ _ x hx n hn hle
  rw [monic_eval] at hx
  have hf : Encodes x (monicWord 31 terms) 0 := hx ▸ monic_ok (by decide : 0 < 31) x terms
  rw [hd] at hle
  change n ≤ 3 at hle
  interval_cases n
  · exact not_fixed (by decide) hf (by decide +kernel :
      testFixed 31 1 (monicWord 31 terms) 3100631566059545 5366767979986968 8826629003800
        [(1692234446735646,7340413045839106),(7347014022994691,1703268503198741),(16777216,30),(256,0)] = true)
  · exact not_fixed (by decide) hf (by decide +kernel :
      testFixed 31 2 (monicWord 31 terms) 847835537022488 6787336868466954 23154220930588
        [(7337084495988253,1706489744594455),(1145794464979468,16617364197404),(8171617662272779,29777328147226),(8195832974809614,29755651398410),(8163981328716544,29790397011728),(1692234446735646,28673488460309),(7347014022994691,1703268503198741),(16777216,30),(256,0)] = true)
  · exact not_fixed (by decide) hf (by decide +kernel :
      testFixed 31 3 (monicWord 31 terms) 4534484939833881 1419572724959238 14388309197853
        [(3941809399729422,5935215458327042),(4238694904830487,6500411981896720),(4252919786248468,6480534789231117),(2556407586686216,3407476830833422),(5067653387386894,4788450667005202),(22071920955408,50335005),(293681392127492,8459685750509829),(5640499432854287,3380627703830),(2278274379153947,32010778379797),(31890552065299,454565384),(2842332485260050,6755502941671428),(7347014022994691,6653392590620),(16777216,30),(256,0)] = true)

theorem place {K : Type*} [Field K] [CharZero K] {b : K} (h : septic b = 0) :
    ∃ O : ValuationSubring K, CharP (ResidueField O) 73 ∧ Red O b 69 := by
  obtain ⟨O,hO,hb⟩ := at_prime (b := b) (r := 69) (c := 735) (by decide : Nat.Prime 73)
    (by decide) irreducible (by
      norm_num [monicVal,terms]
      unfold septic at h
      linear_combination 38288446875*h) (by decide +kernel)
  exact ⟨O,hO,by simpa using hb⟩

end Septic

namespace Cubic

def terms : List ℤ := [-431200,16170,-210]

theorem irreducible : Irreducible (monicVal (X : ℤ[X]) terms) := by
  obtain ⟨hm,hd⟩ := monic_degree terms
  apply irreducible_of_no_fixed (by decide : Nat.Prime 29) hm (by rw [hd]; decide)
  intro K _ _ x hx n hn hle
  rw [monic_eval] at hx
  have hf : Encodes x (monicWord 29 terms) 0 := hx ▸ monic_ok (by decide : 0 < 29) x terms
  rw [hd] at hle
  change n ≤ 1 at hle
  interval_cases n
  · exact not_fixed (by decide) hf (by decide +kernel :
      testFixed 29 1 (monicWord 29 terms) 851973 1512456 5139
        [(262408,858373),(1250074,4124),(461852,592666),(256,28)] = true)

theorem place {K : Type*} [Field K] [CharZero K] {b : K} (h : cubic b = 0) :
    ∃ O : ValuationSubring K, CharP (ResidueField O) 73 ∧ Red O b 38 := by
  obtain ⟨O,hO,hb⟩ := at_prime (b := b) (r := 38) (c := 350) (by decide : Nat.Prime 73)
    (by decide) irreducible (by
      norm_num [monicVal,terms]
      unfold cubic at h
      linear_combination 4900*h) (by decide +kernel)
  exact ⟨O,hO,by simpa using hb⟩

end Cubic

end J2.TripleSeven
