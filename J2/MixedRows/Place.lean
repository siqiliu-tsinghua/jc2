module

public import J2.FiveMixed.First
public import J2.Check.Monic

/-! # A place above 103 for the sextic of the mixed orbit -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial IsLocalRing Good

variable {K : Type*} [Field K] {a b d : K} {f L : K[X]} {O : ValuationSubring K}
open FiveMixed

def sextic : List ℤ := [612322395576320,-7707554629632,56144774400,-261747200,772200,-1320]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
open Check.Packed in
theorem irreducible : Irreducible (monicVal (X : ℤ[X]) sextic) := by
  obtain ⟨hm,hd⟩ := monic_degree sextic
  apply irreducible_of_no_fixed (by decide : Nat.Prime 31) hm (by rw [hd]; decide)
  intro K _ _ x hx n hn hle
  rw [monic_eval] at hx
  have hf : Encodes x (monicWord 31 sextic) 0 := hx ▸ monic_ok (by decide : 0 < 31) x sextic
  rw [hd] at hle
  change n ≤ 3 at hle
  interval_cases n
  · exact not_fixed (by decide) hf (by decide +kernel :
      testFixed 31 1 (monicWord 31 sextic) 33101750738433 24292638130436 94691198728
        [(17639716361502,25289272004114), (26504411283742,14392722587661), (16777216,7693),
         (256,0)] = true)
  · exact not_fixed (by decide) hf (by decide +kernel :
      testFixed 31 2 (monicWord 31 sextic) 15393449056781 30850918190866 47564854550
        [(1155782548742,33062659884305), (6605811745307,111838101510), (1121491227395,128900726798),
         (13280241718534,47715651354), (14349838062867,73519466523), (17639716361502,98786218766),
         (26504411283742,14392722587661), (16777216,7693), (256,0)] = true)
  · exact not_fixed (by decide) hf (by decide +kernel :
      testFixed 31 3 (monicWord 31 sextic) 6631731627276 8758889501 319949584
        [(24314028167709,13301934726430), (21015779088387,12206684176410), (73099838996,353767447),
         (9977243440140,13319164134419), (12133786849798,3346015453726), (23094459833361,103381796629),
         (2267995771661,29768704659739), (4492670733316,64442797576), (4424236209668,64508660993),
         (32985736217885,129068567552), (19800085236225,18764964102938), (26504411283742,56221572608),
         (16777216,7693), (256,0)] = true)

set_option maxRecDepth 4096 in
open Check.Packed in
theorem place [CharZero K] (h : positionForm a 1 = 0) :
    ∃ O : ValuationSubring K, CharP (ResidueField O) 103 ∧ Red O a 40 := by
  obtain ⟨O,hO,hx⟩ := at_prime (b := a) (r := 40) (c := 143) (by decide : Nat.Prime 103)
    (by decide) irreducible (by
      norm_num [monicVal,sextic]
      unfold positionForm at h
      linear_combination 143^5*h) (by decide +kernel)
  exact ⟨O,hO,by simpa using hx⟩

theorem ratio (hd : d ≠ 0) (h : positionForm a d = 0) : positionForm (a/d) 1 = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 6 hd)
  rw [mul_zero,← h]
  unfold positionForm
  field_simp

end J2.MixedRows
