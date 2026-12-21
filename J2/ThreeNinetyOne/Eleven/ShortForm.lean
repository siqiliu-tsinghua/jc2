module

public import J2.ThreeNinetyOne.Eleven.ShortValues

/-! # The two inner factors and the cubic split into explicit linear factors -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

structure Form (f g r w : K[X]) (v z a : K) : Prop where
  nz : v ≠ 0
  gap : z = 0
  small : f = L v * L (-v)^7 * L (-3*v)^7
  large : g = L v^3
  cubic : r = L v * L (-v) * L (-3*v)
  root : Agree 7 w (L v^2)
  param : a = -v^3

namespace Solve

theorem right_eq (s : Core g r w v z a) (hh : Output g r v z a p) :
    g = L p^3 := by
  conv_lhs => rw [g.as_sum_range_C_mul_X_pow' (n:=7) (by have := s.dg; omega)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hh.g₁,hh.g₂,hh.g₃,
    hh.g₄,hh.g₅,hh.g₆,s.one,Good.linear,map_mul,map_pow,map_ofNat,map_zero,map_one]
  ring

theorem cubic_eq (s : Core g r w v z a) (hh : Output g r v z a p) (hn : p ≠ 0) :
    r = L p * L (-p) * L (-3*p) := by
  have he : r.coeff 3 = 3*p^3 := by
    apply mul_left_cancel₀ hn
    rw [hh.r₃]
    ring
  conv_lhs => rw [r.as_sum_range_C_mul_X_pow' (n:=4) (by have := s.dr; omega)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hh.r₁,hh.r₂,he,s.unit,
    Good.linear,map_mul,map_pow,map_ofNat,map_neg,map_one]
  ring

theorem parameter (s : Full f g r w v z a) (ha : a ≠ 0) (hh : Output g r v z a p) :
    p ≠ 0 := by
  intro hp
  subst p
  have hg : g = 1 := by simpa [Good.linear] using right_eq s.toCore hh
  have he : f = r^7 := by simpa [hg] using s.seventh
  have hd := s.df
  rw [he,natDegree_pow] at hd
  apply ha
  rw [hh.param,coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < 3)]
  ring

end Solve

theorem Full.form [CharP K 7] (s : Full f g r w v z a) (ha : a ≠ 0) : Form f g r w v z a := by
  obtain ⟨p,hh⟩ := Solve.solved s.toCore ha
  have hn := Solve.parameter s ha hh
  have hv : v = p := mul_left_cancel₀ hn (hh.vel.trans (pow_two _))
  subst p
  have hg := Solve.right_eq s.toCore hh
  have hr := Solve.cubic_eq s.toCore hh hn
  refine ⟨hn,by rw [hh.gap,sub_self],?_,hg,hr,?_,?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 2 (show g ≠ 0 by rw [hg]; exact pow_ne_zero _ (linear_ne _)))
    rw [s.seventh,hg,hr]
    ring
  · apply s.cube.trans
    rw [hg,show (L v^3)^3 = L v^7*L v^2 by ring]
    simpa only [one_mul] using (power7 (g:=L v) (by simp [Good.linear])).mul (Agree.refl (L v^2))
  apply mul_left_cancel₀ hn
  rw [hh.param,mul_add,hh.r₃]
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  linear_combination v^4*h₇

end Short

end J2.ThreeNinetyOne.Eleven
