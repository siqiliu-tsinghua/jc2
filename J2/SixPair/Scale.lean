module

public import J2.SixPair.Rows
public import J2.Good.Closed
public import J2.Good.Horner

/-! # A common residue-field invariant of every sixfold angle -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Good IsLocalRing

variable {K : Type*} [Field K] {f g l A B R : Polynomial K} {a b J u v w : K}
variable {O : ValuationSubring K}
local notation "red" => residue O

variable [CharZero K]

theorem Pure.lead (h : Pure f g J) :
    29*(f^3-g^2).coeff 29 = J := by
  obtain ⟨l,hl,_⟩ := Good.balance (by decide : 0 < 3) (by decide : 0 < 2)
    (by decide : 0 < 29) h.f0 h.g0 h.jn h.eqn
  have hh := hl.first
  rw [bracket_eq,h.eqn,mul_assoc] at hh
  have ht := congrArg (fun p => coeff p 29) hh
  rw [coeff_natCast_mul,coeff_C_mul,coeff_X_pow_mul,hl.l0,mul_one] at ht
  exact_mod_cast ht

omit [CharZero K] in
theorem scaled_quotient {F G U : Polynomial O} (hf : f.coeff 0 = 1)
    (hF : F.map O.subtype = dilate a f) (hG : G.map O.subtype = dilate a g)
    (hU : GD.Agree 8 (U*F) G) (ht : GD.Agree 8 (l*f) g) :
    O.subtype (U.coeff 7) = l.coeff 7*a^7 := by
  have he := hU.map O.subtype
  rw [Polynomial.map_mul,hF,hG] at he
  have hh : GD.Agree 8 (dilate a l*dilate a f) (dilate a g) := by
    rw [← map_mul]
    exact GD.Agree.of_coeff fun i hi => by rw [coeff_dilate,coeff_dilate,ht.coeff hi]
  have hr := he.trans hh.symm
  rw [GD.Agree,← sub_mul,mul_comm,GD.xpow_cancel (by
    rw [← coeff_zero_eq_eval_zero,coeff_dilate,hf]; simp)] at hr
  rw [← coeff_map,GD.Agree.coeff hr (by decide : 7 < 8),coeff_dilate]

variable [IsAlgClosed K] [CharP (ResidueField O) 29]

theorem Pure.invariant (h : Pure f g J) (hz : f.coeff 1 = 0) (ht : GD.Agree 8 (l*f) g) :
    Red O ((l.coeff 7)^29 * 29^7 / J^7) (3^29) := by
  let := Good.closed_residue O
  obtain ⟨a,F,G,W,ha,hF,hG,hs⟩ := h.reduce red
  have hf : F.coeff 0 = 1 := by
    apply O.subtype_injective
    rw [← coeff_map,hF,coeff_dilate,h.f0,pow_zero,mul_one,map_one]
  obtain ⟨U,hU⟩ := quotient_jet hf 8 G
  have h₁ : (F.map red).coeff 1 = 0 := by
    rw [coeff_map,show F.coeff 1 = 0 by
      apply O.subtype_injective
      rw [← coeff_map,hF,coeff_dilate,hz,zero_mul,map_zero],map_zero]
  have h₂ := hU.map red
  rw [Polynomial.map_mul] at h₂
  obtain ⟨t,hnt,hd,hu⟩ := hs.original h₁ h₂
  have hx : Red O (l.coeff 7*a^7) (3*t^7) :=
    ⟨U.coeff 7,scaled_quotient h.f0 hF hG hU ht,by rw [← coeff_map,hu]⟩
  have hy : Red O ((f^3-g^2).coeff 29*a^29) (t^29) := by
    refine ⟨(F^3-G^2).coeff 29,?_,?_⟩
    · change O.subtype ((F^3-G^2).coeff 29) = _
      rw [← coeff_map,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_pow,hF,hG,
        ← map_pow,← map_pow,← map_sub,coeff_dilate]
    rw [← coeff_map,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_pow,hd]
  refine (hx.pow 29).solve (hy.pow 7) (by simp [hnt]) ?_ (by ring)
  have hj := h.jn
  field_simp
  rw [← h.lead]
  ring

end J2.SixPair
