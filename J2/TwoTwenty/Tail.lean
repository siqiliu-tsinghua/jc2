module

public import J2.TwoTwenty.Tangent

/-! # Lifting the first variation of the resonant tail by normalized division -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K E : Type*} [Field K] [Field E] {A : ValuationSubring K}
  {F G U P Q W : Polynomial A} {φ : A →+* E} {e : A} {d : K}

local notation "D" => (1+X:Polynomial A)

theorem tail_identity {R : Type*} [CommRing R] (u f g k x : R) :
    x*(k^5-u)*f-(x*(g-u^7)*(g+u^7)-u*(x*(f-u^13))) = x*(k^5*f-g^2) := by ring

theorem Variation.lift (h : Variation φ F G U d e P Q) :
    ∃ W : Polynomial A,
      GD.Agree 31 (W.map A.subtype) (C d*((U^5-D).map A.subtype)) ∧
      GD.Agree 31 (W*F) (Q*(G+D^7)-D*P) := by
  have he : GD.Agree 31 (C d*((U^5-D).map A.subtype)*F.map A.subtype)
      ((Q*(G+D^7)-D*P).map A.subtype) := by
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
      h.pG,h.pF]
    rw [GD.Agree,tail_identity]
    apply dvd_mul_of_dvd_right
    simpa only [GD.Agree,Polynomial.map_mul,Polynomial.map_pow] using h.fifth.map A.subtype
  obtain ⟨W,hw⟩ := Good.integral_jet A.subtype h.f0 he
  refine ⟨W,hw,GD.Agree.of_map A.subtype A.subtype_injective ?_⟩
  rw [Polynomial.map_mul]
  exact (hw.mul (GD.Agree.refl _)).trans he

theorem Variation.tail [CharZero K] [IsAlgClosed K] [CharP E 31] [IsLocalHom φ]
    (h : Variation φ F G U d e P Q) :
    ∃ W : Polynomial E, Possible (U.map φ).coeff W.coeff ∧
      GD.Agree 31 (W*(1+X)^13) (Q.map φ*((1+X)^7+(1+X)^7)-(1+X)*P.map φ) := by
  obtain ⟨W,hw,hW⟩ := h.lift
  refine ⟨W.map φ,h.reweight φ h.dn ?_,?_⟩
  · intro i hi ht
    rw [hw.coeff ht,coeff_C_mul,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_add,
      Polynomial.map_one,map_X,coeff_sub,coeff_add,coeff_one,coeff_X,
      ite_eq_right (by omega : i ≠ 0),ite_eq_right (by omega : 1 ≠ i),zero_add,sub_zero]
  · simpa only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_one,map_X,h.small,h.large] using hW.map φ

variable [CharP E 31]

theorem tail_relation (u p q : Polynomial E) (h : 3*u^6*q = 4*p) :
    q*(u^7+u^7)-u*p = 9*q*u^7 := by
  have hp : (31:Polynomial E) = 0 := by exact_mod_cast CharP.cast_eq_zero (Polynomial E) 31
  linear_combination 8*u*h+(u*p-q*u^7)*hp

theorem Direction.nine {q : Polynomial E} (h : Direction q) : Direction (9*q) := by
  have h₉ : (9:E) ≠ 0 := by
    rw [← Nat.cast_ofNat]; exact Good.natCast_nonzero (by decide) (by decide)
  rw [← map_ofNat C 9]
  exact ⟨mul_ne_zero (C_ne_zero.mpr h₉) h.nz,(natDegree_C_mul_le ..).trans h.small,
    dvd_mul_of_dvd_right h.start _⟩

theorem tail_invert {w q : Polynomial E}
    (hw : GD.Agree 31 (w*(1+X)^13) (q*(1+X)^7)) :
    GD.Agree 31 w ((1+X)^25*q) := by
  have hh := pow31 (k := (1+X : Polynomial E)) (by simp)
  have hx : GD.Agree 31 ((1+X)^7) ((1+X:Polynomial E)^25*(1+X)^13) := by
    rw [← pow_add,show 25+13 = 7+31 by rfl,pow_add]
    simpa only [mul_one] using (GD.Agree.refl ((1+X:Polynomial E)^7)).mul hh.symm
  have he := hw.trans ((GD.Agree.refl q).mul hx)
  rw [GD.Agree,← mul_assoc q,mul_comm q,← sub_mul,mul_comm _ ((1+X)^13),
    GD.xpow_cancel (by simp)] at he
  exact he

theorem Near.exceptional [CharZero K] [IsAlgClosed K] [IsLocalHom φ] (h : Near φ F G U) :
    ∃ q : Polynomial E, Direction q ∧
      Possible ((1+X:Polynomial E)^25).coeff ((1+X)^25*q).coeff := by
  obtain ⟨_,_,_,Q,hv⟩ := h.variation
  obtain ⟨w,hw,he⟩ := hv.tail
  rw [tail_relation _ _ _ hv.exact] at he
  have ht := tail_invert he
  exact ⟨_,hv.direction.nine,hw.congr (fun i hi => h.root.coeff (by omega : i < 31))
    (fun _ _ hi => ht.coeff hi)⟩

end J2.TwoTwenty
