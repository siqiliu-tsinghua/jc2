module

public import J2.ThreeNinetyOne.Eleven.SepticRatios

/-! # Normalizing the two response columns at a nonzero velocity -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Test

/-- The normalized upper rows reduce to the same constant and seventh
coefficients. Only the ratios, and not the two multipliers, need to be integral. -/
def Pattern (O : ValuationSubring K) (tall : Bool) (n : ℕ) (r : ℕ → K) : Prop :=
  ∀ i < n, ∃ c, Red O c (weightAt tall i) ∧ r i = r 0*c

variable {tall : Bool}

theorem pattern_of_ratio {T W : ℕ → K}
    (hr : ∀ i < n, Red O (T i) ((weightAt tall i:ResidueField O)*A)) (hn : A ≠ 0)
    (hc : ∀ i < n, W 0*T i - T 0*W i = 0) : Pattern O tall n W := by
  intro i hi
  have ht := hr 0 (by omega)
  rw [show weightAt tall 0 = 1 from rfl,Nat.cast_one,one_mul] at ht
  refine ⟨T i/T 0,?_,?_⟩
  · rw [div_eq_mul_inv]
    simpa only [mul_assoc,mul_inv_cancel₀ hn,mul_one] using (hr i hi).mul (ht.inv hn)
  rw [← mul_div_assoc,eq_div_iff (ht.ne hn),mul_comm (W i)]
  exact (sub_eq_zero.mp (hc i hi)).symm

theorem cross2 [CharZero K] (x : Lifted O f g h u v z F G H U V Z) (hi : i < 10) :
    high2 h.coeff 0*low2 h.coeff u v z (2+i) -
      low2 h.coeff u v z (2+0)*high2 h.coeff i = 0 := by
  obtain ⟨r,s,j,hj,hn⟩ := x.second
  have ha := second_rows x.unit hj hi
  have hb := second_rows x.unit hj (by decide : 0 < 10)
  apply mul_left_cancel₀ hn
  linear_combination high2 h.coeff 0*ha-high2 h.coeff i*hb

theorem cross3 (x : Lifted O f g h u v z F G H U V Z) (hi : i < 9) :
    high3 h.coeff 0*low3 h.coeff u v z (3+i) -
      low3 h.coeff u v z (3+0)*high3 h.coeff i = 0 := by
  obtain ⟨r,s,j,hj,hn⟩ := x.third
  have ha := third_rows x.unit hj hi
  have hb := third_rows x.unit hj (by decide : 0 < 9)
  apply mul_left_cancel₀ hn
  linear_combination high3 h.coeff 0*ha-high3 h.coeff i*hb

variable [CharP (ResidueField O) 7]

theorem pattern₂ [CharZero K] (x : Lifted O f g h u v z F G H U V Z)
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) tall)) (hn : V^2+Z ≠ 0) :
    Pattern O tall 10 (high2 h.coeff) := by
  refine pattern_of_ratio (T:=fun i => low2 h.coeff u v z (2+i)) ?_
    (mul_ne_zero (char_ne 3 (by decide)) hn) (fun _ hi => cross2 x hi)
  intro i hi
  have hr := (residue_rules O).second (by decide) hh x.ru x.rv x.rz (2+i) (by omega)
  rw [second tall U V Z hi] at hr
  exact hr

theorem patterns [CharZero K] (x : Lifted O f g h u v z F G H U V Z)
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) tall)) (hv : V ≠ 0) :
    Pattern O tall 10 (high2 h.coeff) ∧ Pattern O tall 9 (high3 h.coeff) := by
  have hv₂ := pow_ne_zero 2 hv
  have hn : V^2+Z ≠ 0 ∧ 3*V^2-Z ≠ 0 := by
    rcases directions x hh hv with hz|hz
    · rw [hz,add_zero,sub_zero]
      exact ⟨hv₂,mul_ne_zero (char_ne 3 (by decide)) hv₂⟩
    rw [hz,show V^2+4*V^2 = 5*V^2 by ring,show 3*V^2-4*V^2 = -(V^2) by ring]
    exact ⟨mul_ne_zero (char_ne 5 (by decide)) hv₂,neg_ne_zero.mpr hv₂⟩
  refine ⟨pattern₂ x hh hn.1,?_⟩
  refine pattern_of_ratio (T:=fun i => low3 h.coeff u v z (3+i)) ?_
    (mul_ne_zero (mul_ne_zero (char_ne 4 (by decide)) hv) hn.2) (fun _ hi => cross3 x hi)
  intro i hi
  have hr := (residue_rules O).third (by decide) hh x.ru x.rv x.rz (3+i) (by omega)
  rw [third tall U V Z hi] at hr
  exact hr

end Septic

end J2.ThreeNinetyOne.Eleven
