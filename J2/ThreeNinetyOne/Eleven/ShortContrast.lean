module

public import J2.ThreeNinetyOne.Eleven.ShortChange

/-! # A triangular difference of the two second-response bands -/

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

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

namespace Window

def contrast (v z : K) (h : K[X]) (i : ℕ) :=
  v⁻¹^i*(6*low2 h.coeff 1 v z (7+i)) - h.coeff 7*(v⁻¹^i*(6*low2 h.coeff 1 v z i))

def principal (a e p q u b : K) : ℕ → K
  | 1 => -e+2*u*b+3*u
  | 2 => a*e-2*e+3*p
  | 3 => a*p-e*b+3*e-p-2*q
  | _ => 0

def correction (a s t e p q m u b : K) : ℕ → K
  | 1 => -1586832*a*m - 1682249*e - 1690752*m + 2410*u*b - 38565*u
  | 2 => 425040*a^2*m + 156137*a*e - 3850368*a*m - 3091680*s*m - 3166354*e -
      2586693*p + 16872*m*b + 1889664*m
  | 3 => 425040*a*s*m + 216857*a*p + 16872*a*m*b + 809856*a*m - 6009984*s*m -
      4171488*t*m + 7231*e*b - 578469*e - 4950473*p - 3645394*q
  | _ => 0

set_option maxHeartbeats 1500000 in
theorem expression (hv : v ≠ 0) (hu : h.coeff 0 = 1) (hi : 0 < i) (hj : i ≤ 3) (z : K) :
    contrast v z h i = principal (front v h 1) (changeAt v h 1) (changeAt v h 2)
      (changeAt v h 3) (v*h.coeff 6) (v⁻¹^2*z) i +
    7 * correction (front v h 1) (front v h 2) (front v h 3) (changeAt v h 1)
      (changeAt v h 2) (changeAt v h 3) (h.coeff 7) (v*h.coeff 6) (v⁻¹^2*z) i := by
  interval_cases i <;>
    norm_num [contrast,low2,peel,back,force2,move,hu,principal,correction,changeAt,rear,front,
      coeff_dilate] <;> field_simp <;> ring

set_option maxHeartbeats 900000 in
theorem reduce {s t m : K} (ha : a ∈ O) (hs : s ∈ O) (ht : t ∈ O) (he : e ∈ O)
    (hp : p ∈ O) (hq : q ∈ O) (hm : m ∈ O) (hu : u ∈ O) (hb : b ∈ O)
    (hi : 0 < i) (hj : i ≤ 3) :
    Cong7 O (principal a e p q u b i + 7*correction a s t e p q m u b i)
      (principal a e p q u b i) := by
  refine ⟨?_,_,?_,rfl⟩
  all_goals
    interval_cases i <;> simp only [correction,principal]
    all_goals repeat' first
      | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply neg_mem | apply pow_mem
      | exact (Red.ofNat O _).mem

theorem reduced [CharZero K] [CharP (ResidueField O) 7] (pr : Profile O f g h r t l w v z c e W)
    (sol : Solid O r c) (hb : Bands O (Good.dilate v⁻¹ w) β) (hi : 0 < i) (hj : i ≤ 3) :
    Cong7 O (contrast v z h i) (principal (front v h 1) (changeAt v h 1) (changeAt v h 2)
      (changeAt v h 3) (v*h.coeff 6) (v⁻¹^2*z) i) := by
  have hf (i) (hi : i < 7) := (front_red pr sol hb hi).mem
  have hm := (at_seven pr sol).mem
  have hd (i) (hi : i < 7) : changeAt v h i ∈ O :=
    sub_mem (rear_mem pr sol hb hi) (mul_mem hm (hf _ hi))
  rw [expression pr.nz pr.stage.source.sys.one hi hj]
  exact reduce (hf _ (by decide)) (hf _ (by decide)) (hf _ (by decide)) (hd _ (by decide))
    (hd _ (by decide)) (hd _ (by decide)) hm (mul_mem pr.stage.vel.mem (sixth pr sol hb).left)
    pr.gap.mem hi hj

end Window

end Short

end J2.ThreeNinetyOne.Eleven
