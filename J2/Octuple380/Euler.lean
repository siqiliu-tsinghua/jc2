module

public import J2.Octuple380.Gap

/-! # A degree-five identity after eliminating the auxiliary quotient -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open Good GD
local notation "δ" => GD.radial
local notation "Φ" => frobenius K 7

def residue (A B E D : K[X]) : K[X] :=
  D^2*(δ A*D*B*E+5*A*δ D*B*E-δ B*A*D*E-3*B*A*D*δ E)

theorem radial_map (φ : K →+* K) (P : K[X]) : δ (P.map φ) = (δ P).map φ := by
  rw [GD.radial,GD.radial,Polynomial.map_mul,map_X,derivative_map]

theorem eliminate (e : (3*W+δ W)*T-δ T*W = 3*Z*T)
    (h : R*(N-M) = C c*X^3*W) (ht : T = R*M) :
    R^2*(δ N*M-δ M*N) = 3*(C c*X^3)*Z*T := by
  have hd := congrArg GD.radial h
  subst T
  simp only [GD.radial,derivative_mul,derivative_sub,derivative_C,derivative_X_pow,
    Nat.cast_ofNat,map_ofNat] at hd e ⊢
  linear_combination R*M*hd-X*(derivative R*M+R*derivative M)*h+C c*X^3*e

theorem residue_identity (A B E D : K[X]) :
    (A*B^3*E^4)^2*(δ (A*D^5)*(B*E^3)-δ (B*E^3)*(A*D^5)) =
      residue A B E D*(A*B^2*E^3*D^2*(A*B^4*E^7)) := by
  simp only [residue,GD.radial,derivative_mul,derivative_pow,Nat.cast_ofNat,map_ofNat]
  ring

variable [CharP K 7]

theorem Factors.euler (s : Factors A B E D)
    (h : Special (A^2*B*D^7) (A*B^4*E^7) L c) :
    (residue A B E D).map Φ = 3*(C c*X^3)*contract 7 ((A^2*B*D^7)^2) := by
  obtain ⟨hr,he,hg⟩ := s.products
  have ht := eliminate h.equation (h.shrink he hg)
    (show (A*B^4*E^7).map Φ = (A*B^3*E^4).map Φ*(B*E^3).map Φ by
      rw [← Polynomial.map_mul,← hg])
  rw [radial_map,radial_map,← Polynomial.map_mul,← Polynomial.map_mul,
    ← Polynomial.map_sub,← Polynomial.map_pow,← Polynomial.map_mul,residue_identity,
    show (A^2*B*D^7)^4*(A*B^4*E^7)^3 =
      (A^2*B*D^7)^2*(A*B^2*E^3*D^2)^7 by ring,
    contract_mul_power (by decide : 7 ≠ 0)] at ht
  have hn : (A*B^2*E^3*D^2*(A*B^4*E^7)).coeff 0 = 1 :=
    unit_origin_mul (unit_origin_mul (unit_origin_mul
      (unit_origin_mul s.a0 (unit_origin_pow s.b0 2)) (unit_origin_pow s.e0 3))
      (unit_origin_pow s.d0 2)) h.balance.g0
  apply mul_right_cancel₀ (ne_zero
    (show ((A*B^2*E^3*D^2*(A*B^4*E^7)).map Φ).coeff 0 = 1 by rw [coeff_map,hn,map_one]))
  rw [← Polynomial.map_mul,ht]
  simp only [Polynomial.map_mul]
  ring

theorem Factors.read (s : Factors A B E D)
    (h : Special (A^2*B*D^7) (A*B^4*E^7) L c) (i : ℕ) :
    (residue A B E D).coeff (i+3) ^ 7 =
      3*((A*D^5).coeff 3-(B*E^3).coeff 3)^7 * ((A^2*B*D^7)^2).coeff (i*7) := by
  have ht := congrArg (fun p : K[X] => p.coeff (i+3)) (s.euler h)
  rw [coeff_map,← (s.matching h).2,mul_assoc,
    mul_right_comm (C _) (X^3),coeff_ofNat_mul,coeff_mul_X_pow,coeff_C_mul,
    coeff_contract (by decide : 7 ≠ 0),← mul_assoc] at ht
  exact ht

end J2.Octuple380
