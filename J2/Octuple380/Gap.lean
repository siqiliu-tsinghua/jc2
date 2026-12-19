module

public import J2.Octuple380.Factors

/-! # The third coefficient of the two shorter products -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open Good GD
local notation "δ" => GD.radial
local notation "Φ" => frobenius K 7

variable [CharP K 7]

theorem Special.shrink (h : Special f g L c) (hR : f^5*g^4=(R*N)^7) (hg : g=R*M) :
    R.map Φ * (N.map Φ-M.map Φ) = C c*X^3*contract 7 (L*g^4) := by
  have he : (R*N)^7 = (L*g^4)*(expand K 7 (C c*X^3)) + g^7 := by
    rw [← hR,map_mul,map_pow,expand_C,expand_X]
    linear_combination g^4*h.diff
  have hc := congrArg (contract 7) he
  rw [contract_add (by decide : 7 ≠ 0),contract_mul_expand (by decide : 7 ≠ 0),
    contract_power (by decide : 7 ≠ 0),contract_power (by decide : 7 ≠ 0),
    Polynomial.map_mul] at hc
  rw [mul_sub,hc,hg,Polynomial.map_mul]
  ring

theorem third_gap (hr : R.coeff 0 = 1) (hw : W.coeff 0 = 1)
    (he : R.map Φ*(N.map Φ-M.map Φ)=C c*X^3*W) :
    Agree 3 N M ∧ Φ (N.coeff 3-M.coeff 3) = c := by
  have hp : Agree 3 (N.map Φ) (M.map Φ) := by
    apply (xpow_cancel (f := R.map Φ) (by simp [← coeff_zero_eq_eval_zero,hr])).mp
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨Agree.of_map Φ (frobenius_inj K 7) hp,?_⟩
  have hk := congrArg (fun p : K[X] => p.coeff 3) he
  rw [read3,mul_right_comm (C c),show (3:ℕ)=0+3 by decide,
    coeff_mul_X_pow,coeff_C_mul,hw,mul_one] at hk
  rw [coeff_sub,coeff_sub,coeff_sub,coeff_sub,
    hp.coeff (by decide : 2 < 3),hp.coeff (by decide : 1 < 3),hp.coeff (by decide : 0 < 3),
    coeff_map,hr,map_one,one_mul,sub_self,sub_self,sub_self,mul_zero,mul_zero,mul_zero,
    add_zero,add_zero,add_zero,coeff_map,coeff_map,← map_sub] at hk
  exact hk

omit [CharP K 7] in
theorem Factors.products (s : Factors A B E D) :
    (A*B^3*E^4).coeff 0 = 1 ∧ (A^2*B*D^7)^5*(A*B^4*E^7)^4 =
    (A*B^3*E^4*(A*D^5))^7 ∧ A*B^4*E^7 = A*B^3*E^4*(B*E^3) :=
  ⟨unit_origin_mul (unit_origin_mul s.a0 (unit_origin_pow s.b0 _)) (unit_origin_pow s.e0 _),
    by ring,by ring⟩

theorem Factors.matching (s : Factors A B E D)
    (h : Special (A^2*B*D^7) (A*B^4*E^7) L c) :
    Agree 3 (A*D^5) (B*E^3) ∧ Φ ((A*D^5).coeff 3-(B*E^3).coeff 3) = c := by
  obtain ⟨hr,he,hg⟩ := s.products
  exact third_gap hr (by rw [coeff_contract (by decide : 7 ≠ 0),zero_mul]
                         exact unit_origin_mul h.balance.l0 (unit_origin_pow h.balance.g0 _))
    (h.shrink he hg)

theorem Factors.gap (s : Factors A B E D)
    (h : Special (A^2*B*D^7) (A*B^4*E^7) L c) :
    (A*D^5).coeff 3 ≠ (B*E^3).coeff 3 := by
  intro he
  apply h.nonzero
  rw [← (s.matching h).2,he,sub_self,map_zero]

end J2.Octuple380
