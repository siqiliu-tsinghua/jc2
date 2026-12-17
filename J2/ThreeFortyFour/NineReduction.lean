module

public import J2.ThreeFortyFour.NineTests

/-! # Specializing the three Hankel relations at a valuation above 31 -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyFour.Nine
open Polynomial TwoTwenty IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {f g k : Polynomial K} {J : K}

theorem impossible (h : Pure 3 4 f g J) (hk : GD.Jet 1 3 31 f k)
    (hs : Singular k.coeff) : False := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 31)
  let E := AlgebraicClosure (ResidueField A)
  let φ := (algebraMap (ResidueField A) E).comp (residue A)
  obtain ⟨d,F,G,l,_,hF,hG,ht⟩ := h.reduce φ
  have hf : F.coeff 0 = 1 := by
    apply A.subtype_injective
    rw [← coeff_map,hF,Good.coeff_dilate,h.f0,pow_zero,one_mul,map_one]
  have hq : GD.Agree 31 (Good.dilate d k*F.map A.subtype) (G.map A.subtype) := by
    rw [hF,hG,← map_mul]
    exact Good.agree_stretch (h.fifth hk).1 d
  obtain ⟨U,hU⟩ := Good.integral_jet A.subtype hf hq
  have hu : U.coeff 0 = 1 := by
    apply A.subtype_injective
    rw [← coeff_map,hU.coeff (by decide),Good.coeff_dilate,coeff_zero_eq_eval_zero,
      hk.value,pow_zero,mul_one,map_one]
  have he : GD.Agree 31 (U^3) F := by
    apply GD.Agree.of_map A.subtype A.subtype_injective
    rw [Polynomial.map_pow,hF]
    apply (hU.pow 3).trans
    rw [← map_pow]
    have hh := hk.congr
    rw [pow_one] at hh
    exact Good.agree_stretch hh d
  have hv : Singular U.coeff := by
    apply Singular.of_map A.subtype A.subtype_injective
    apply (hs.dilate d).congr
    intro i hi
    rw [← coeff_map,hU.coeff (by omega)]
  refine candidate_false (p := U.map φ) ?_ ?_ ?_ ht.candidates
  · exact (hv.map φ).congr fun _ _ => (coeff_map ..).symm
  · rw [coeff_map,hu,map_one]
  · rw [← Polynomial.map_pow]
    exact he.map φ

end J2.ThreeFortyFour.Nine
