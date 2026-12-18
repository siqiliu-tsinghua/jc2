module

public import J2.Seven348.Input
public import J2.Check.Monic

/-! # Choosing a prime over the unused simple angle -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

open Check.Packed Good IsLocalRing

namespace Conjugate

/-- Scaling an angle by 169 gives this monic polynomial. -/
def terms : List ℤ := [-90213291896832,289145166336,-1131015600,586768,-5044]

set_option maxRecDepth 4096 in
theorem irreducible : Irreducible (monicVal (X : ℤ[X]) terms) := by
  obtain ⟨hm,hd⟩ := monic_degree terms
  apply irreducible_of_no_fixed (by decide : Nat.Prime 67) hm (by rw [hd]; decide)
  intro K _ _ x hx n hn hle
  rw [monic_eval] at hx
  have hf : Encodes x (monicWord 67 terms) 0 := hx ▸ monic_ok (by decide : 0 < 67) x terms
  rw [hd] at hle
  change n ≤ 2 at hle
  interval_cases n
  · exact not_fixed (by decide) hf (by decide +kernel :
      testFixed 67 1 (monicWord 67 terms) 164233811465 129469791547 1109144892
        [(116874086966,35201418007),(9348202285,270784793348),(189012314156,119025203),
         (4294967296,1110447910),(65536,0),(256,0)] = true)
  · exact not_fixed (by decide) hf (by decide +kernel :
      testFixed 67 2 (monicWord 67 terms) 271106900790 257918582840 654643510
        [(198595853871,120460422148),(263051421973,520429069),(30656233748,305463325),
         (258235515409,78200644674),(47297727283,221199382),(266928464932,707207692),
         (275382419217,973673744),(69041071656,51911079204),(189012314156,30470452033),
         (4294967296,1110447910),(65536,0),(256,0)] = true)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {s : Finset K}

theorem choose (hs : s.card ≤ 3) : ∃ b : K, b ∉ s ∧ monicVal (169*b) terms = 0 := by
  let f := monicVal (X : ℤ[X]) terms
  have hm : f.Monic := (monic_degree terms).1
  have hd : f.natDegree = 5 := (monic_degree terms).2
  have hi := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp irreducible
  let F := f.map (algebraMap ℤ K)
  have hh : F.Separable := by
    have hv : F = (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) := by
      rw [Polynomial.map_map]
      exact congrArg (fun φ : ℤ →+* K => f.map φ) (Subsingleton.elim _ _)
    rw [hv]
    exact hi.separable.map
  have hc : F.roots.toFinset.card = 5 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hh),
      ← (IsAlgClosed.splits F).natDegree_eq_card_roots,hm.natDegree_map,hd]
  obtain ⟨b,hb,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (s.image (fun t => 169*t)).card < F.roots.toFinset.card by
      rw [hc]; exact (Finset.card_image_le.trans hs).trans_lt (by decide))
  have hx : 169*(b/169) = b := by ring
  refine ⟨b/169,fun h => hn (Finset.mem_image.mpr ⟨_,h,hx⟩),?_⟩
  rw [hx,← monic_eval,aeval_def,← eval_map]
  exact (mem_roots (hm.map _).ne_zero).mp (Multiset.mem_toFinset.mp hb)

theorem place (hs : s.card ≤ 3) :
    ∃ (A : ValuationSubring K) (b : K), CharP (ResidueField A) 17 ∧ b ∉ s ∧
      monicVal (169*b) terms = 0 ∧ Red A b 7 := by
  obtain ⟨b,hb,h⟩ := choose hs
  obtain ⟨A,hA,hr⟩ := at_prime (b := b) (r := 7) (c := 169) (by decide : Nat.Prime 17)
    (by decide) irreducible (by simpa using h) (by decide +kernel)
  exact ⟨A,b,hA,hb,h,by simpa using hr⟩

end Conjugate

end J2.Seven348.Triple
