module

public import J2.ElevenAdic.Tune

/-! # Exact valuation of the angular source and a linear choice of the scaling coordinate -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {j k i m n : ℕ} {f g : K[X]} {J a : K}
variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O

variable {F G : Polynomial O}

def delta {R : Type*} [CommRing R] (f g : R[X]) := (f^5-g^3).coeff 29

theorem integral_source [CharZero K] (h : Pure (F.map O.subtype) (G.map O.subtype) J) :
    bracket 5 3 F G = C (29*delta F G)*X^29 := by
  apply Polynomial.map_injective O.subtype O.subtype_injective
  rw [← bracket_map,bracket_eq,h.eqn,source h,Polynomial.map_mul,map_C,map_mul O.subtype,map_ofNat O.subtype,
    delta,← coeff_map (f := O.subtype),Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_pow,
    Polynomial.map_pow,map_X]

theorem integral_g0 (h : Pure (F.map O.subtype) (G.map O.subtype) J) : G.coeff 0 = 1 := by
  apply O.subtype_injective
  rw [← coeff_map,h.g0,map_one]

theorem integral_dg (h : Pure (F.map O.subtype) (G.map O.subtype) J) : G.natDegree = 18 := by
  rw [← natDegree_map_eq_of_injective O.subtype_injective G,h.dg]

theorem integral_angle [CharZero K] (h : Pure (F.map O.subtype) (G.map O.subtype) J) :
    5*derivative F*G-3*F*derivative G = C (29*delta F G)*X^28 := by
  have he := integral_source h
  rw [bracket] at he
  push_cast at he
  ext1 i
  have hx : X*(5*derivative F*G-3*F*derivative G) = X*(C (29*delta F G)*X^28) := by
    linear_combination he
  have ht := congrArg (fun f => coeff f (i+1)) hx
  rwa [coeff_X_mul,coeff_X_mul] at ht

variable [CharP (ResidueField O) 29]

theorem Index.partner [CharZero K] (hi : Index j k) (h : Pure (F.map O.subtype) (G.map O.subtype) J)
    (hf : F.map red = Good.linear 1^j) : G.map red = Good.linear 1^k := by
  refine hi.companion (by rw [coeff_map,integral_g0 h,map_one])
    (natDegree_map_le.trans (integral_dg h).le) ?_
  have ht : (29:E) = 0 := CharP.cast_eq_zero E 29
  rw [← hf,bracket_map,integral_source h,Polynomial.map_mul,map_C,map_mul,map_ofNat,ht,
    zero_mul,map_zero,zero_mul]

theorem Index.delta_unit (hi : Index j k) (hf : F.map red = Good.linear 1^j)
    (hg : G.map red = Good.linear 1^k) : red (delta F G) ≠ 0 := by
  rw [delta,← coeff_map,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_pow,hf,hg]
  exact hi.nonzero

theorem normalize_left (hi : Index j k) (hf : F.map red = Good.linear 1^j) :
    ∃ a : O, red a = 1 ∧ (stretch a F).coeff 1 = j := by
  have hn : (j:E) ≠ 0 :=
    natCast_nonzero (p := 29) hi.left.1 (hi.left.2.trans_lt (by decide))
  have he : red (F.coeff 1) = j := by
    rw [← coeff_map,hf,coeff_linear]; simp
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit _).mp (he.trans_ne hn))
  refine ⟨j*b,?_,?_⟩
  · rw [map_mul,map_natCast,← he,← map_mul,hb,map_one]
  rw [stretch_coeff,pow_one,mul_left_comm,hb,mul_one]

omit [CharP (ResidueField O) 29] in
theorem preserve {a : O} (ha : red a = 1) (F : Polynomial O) :
    (stretch a F).map red = F.map red := by
  rw [stretch_map,ha]
  ext i
  rw [coeff_dilate,one_pow,mul_one]

end J2.ElevenAdic
