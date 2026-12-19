module

public import J2.Octuple380.Euler

/-! # A dilation-invariant system in four factors -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open Good GD
local notation "δ" => GD.radial
local notation "Φ" => frobenius K 7

def gap (A B E D : K[X]) : K := (A*D^5).coeff 3-(B*E^3).coeff 3

structure Feasible (A B E D : K[X]) : Prop extends Factors A B E D where
  matching : Agree 3 (A*D^5) (B*E^3)
  distinct : gap A B E D ≠ 0
  rule : ∀ i : ℕ, (residue A B E D).coeff (i+3) ^ 7 =
      3*(gap A B E D)^7 * ((A^2*B*D^7)^2).coeff (i*7)
  compatible : ∃ U H, Compatible (A^2*B*D^7) U H

theorem Special.feasible [CharP K 7] [IsAlgClosed K] (h : Special f g L c) :
    ∃ A B E D : K[X], Feasible A B E D := by
  obtain ⟨A,B,E,D,s,rfl,rfl⟩ := h.factor
  exact ⟨A,B,E,D,s,(s.matching h).1,sub_ne_zero.mpr (s.gap h),s.read h,h.compatible⟩

local notation "σ" => Good.dilate

theorem dilate_radial (d : K) (f : K[X]) : δ (σ d f) = σ d (δ f) := by
  rw [GD.radial,GD.radial,derivative_dilate,map_mul,dilate_X]
  ring

theorem dilate_gap (d : K) (A B E D : K[X]) :
    gap (σ d A) (σ d B) (σ d E) (σ d D) = gap A B E D*d^3 := by
  simp only [gap,← map_pow,← map_mul,coeff_dilate,sub_mul]

theorem dilate_residue (d : K) (A B E D : K[X]) :
    residue (σ d A) (σ d B) (σ d E) (σ d D) = σ d (residue A B E D) := by
  simp only [residue,map_pow,map_mul,map_add,map_sub,map_ofNat,dilate_radial]

theorem Feasible.stretch (s : Feasible A B E D) (hd : d ≠ 0) :
    Feasible (σ d A) (σ d B) (σ d E) (σ d D) := by
  have df := s.df
  have dg := s.dg
  have da := dilate_degree A d
  have db := dilate_degree B d
  have de := dilate_degree E d
  have dd := dilate_degree D d
  refine ⟨⟨?_,?_,?_,?_,by omega,by omega⟩,?_,?_,?_,?_⟩
  · simp [coeff_dilate,s.a0]
  · simp [coeff_dilate,s.b0]
  · simp [coeff_dilate,s.e0]
  · simp [coeff_dilate,s.d0]
  · exact Agree.of_coeff fun i hi => by
      simp only [← map_pow,← map_mul,coeff_dilate,s.matching.coeff hi]
  · rw [dilate_gap]
    exact mul_ne_zero s.distinct (pow_ne_zero 3 hd)
  · intro i
    simp only [dilate_gap,dilate_residue,← map_pow,← map_mul,coeff_dilate,
      mul_pow,s.rule,pow_add,pow_mul]
    ring
  obtain ⟨U,H,h⟩ := s.compatible
  exact ⟨_,_,by simpa only [map_mul,map_pow] using h.stretch d⟩

theorem Feasible.degree (s : Feasible A B E D) : (A^2*B*D^7).natDegree ≤ 8 := by
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ (ne_zero s.a0)) (ne_zero s.b0))
    (pow_ne_zero _ (ne_zero s.d0)),natDegree_mul (pow_ne_zero _ (ne_zero s.a0))
    (ne_zero s.b0),natDegree_pow,natDegree_pow]
  exact s.df

end J2.Octuple380
