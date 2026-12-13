module

public import J2.TwoTwenty.Near
public import J2.TwoTwenty.Binomial
public import J2.Good.ProjectivePair

/-! # A common first variation at the exceptional corner -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K E : Type*} [Field K] [Field E] {A : ValuationSubring K}
  {F G U P Q : Polynomial A} {φ : A →+* E} {e : A} {d : K}

local notation "D" => (1+X:Polynomial A)

structure Variation (φ : A →+* E) (F G U : Polynomial A) (d : K) (e : A)
    (P Q : Polynomial A) : Prop extends Near φ F G U where
  dn : d ≠ 0
  pe : A.subtype e = d*31
  pF : P.map A.subtype = C d*(F-D^13).map A.subtype
  pG : Q.map A.subtype = C d*(G-D^7).map A.subtype
  active : φ e ≠ 0 ∨ P.map φ ≠ 0 ∨ Q.map φ ≠ 0

theorem Near.variation [CharZero K] [IsAlgClosed K] (h : Near φ F G U) :
    ∃ d e P Q, Variation φ F G U d e P Q := by
  obtain ⟨d,e,P,Q,hd,he,hP,hQ,ha⟩ := Good.projective_pair φ (by norm_num : (31:K) ≠ 0)
    ((F-D^13).map A.subtype) ((G-D^7).map A.subtype)
  exact ⟨d,e,P,Q,h,hd,he,hP,hQ,ha⟩

theorem Variation.bounds (h : Variation φ F G U d e P Q) :
    P.natDegree ≤ 13 ∧ Q.natDegree ≤ 18 := by
  rw [← natDegree_map_eq_of_injective A.subtype_injective (p := P),
    ← natDegree_map_eq_of_injective A.subtype_injective (p := Q),h.pF,h.pG,
    natDegree_C_mul h.dn,natDegree_C_mul h.dn,
    natDegree_map_eq_of_injective A.subtype_injective,
    natDegree_map_eq_of_injective A.subtype_injective]
  exact ⟨(natDegree_sub_le ..).trans (max_le h.df (one_add_degree 13).le),
    (natDegree_sub_le ..).trans (max_le h.dg ((one_add_degree 7).le.trans (by decide)))⟩

theorem Variation.low (h : Variation φ F G U d e P Q) :
    P.coeff 0 = 0 ∧ P.coeff 1 = 0 ∧ Q.coeff 0 = 0 := by
  refine ⟨A.subtype_injective ?_,A.subtype_injective ?_,A.subtype_injective ?_⟩
  all_goals
    rw [← coeff_map]
    first | rw [h.pF] | rw [h.pG]
    rw [coeff_C_mul,coeff_map,coeff_sub,coeff_one_add_X_pow]
    simp [h.f0,h.g0,h.first]

theorem variation_identity {R : Type*} [CommRing R] (x f g u b : R) :
    (x*(g-u^7))*(g^2+g*u^7+u^14) - (x*(f-u^13))*(f^3+f^2*u^13+f*u^26+u^39) -
      x*31*u^21*b =
    x*(g^3-f^4)+x*u^21*(u^31-1-31*b) := by
  ring

theorem Variation.identity (h : Variation φ F G U d e P Q) :
    GD.Agree 31 (Q*(G^2+G*D^7+D^14) - P*(F^3+F^2*D^13+F*D^26+D^39))
      (C e*D^21*binomial A) := by
  apply GD.Agree.of_map A.subtype A.subtype_injective
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_sub,
    map_C,h.pe,h.pF,h.pG,map_mul,map_ofNat]
  rw [GD.Agree,variation_identity]
  apply dvd_add
  · apply dvd_mul_of_dvd_right
    simpa only [GD.Agree,Polynomial.map_pow] using h.balance.map A.subtype
  · apply dvd_mul_of_dvd_right
    simpa only [GD.Agree,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,
      Polynomial.map_mul,Polynomial.map_ofNat,Polynomial.map_add] using
      binomial_agree.map A.subtype

theorem variation_reduce {R : Type*} [CommRing R] (x y u : R) :
    y*((u^7)^2+u^7*u^7+u^14) - x*((u^13)^3+(u^13)^2*u^13+u^13*u^26+u^39) =
      u^14*(3*y-4*u^25*x) := by ring

theorem Variation.reduced (h : Variation φ F G U d e P Q) :
    GD.Agree 31 (3*(Q.map φ) - 4*(1+X)^25*(P.map φ))
      (C (φ e)*(1+X)^7*(binomial A).map φ) := by
  have he := h.identity.map φ
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_one,map_X,map_C,h.small,h.large] at he
  rw [variation_reduce,show C (φ e)*(1+X)^21*(binomial A).map φ =
      (1+X)^14*(C (φ e)*(1+X)^7*(binomial A).map φ) by
      rw [← mul_assoc ((1+X)^14),mul_left_comm _ (C _),← pow_add]] at he
  rw [GD.Agree,← mul_sub,GD.xpow_cancel (by simp)] at he
  exact he

end J2.TwoTwenty
