module

public import J2.ThreeNinetyOne.Eleven.ShortRefined

/-! # The linear term of the outer root is divisible by seven times the velocity -/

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

/-- Testing against every scale strictly below the reciprocal of seven
detects membership in the principal ideal. -/
theorem test_seven [CharZero K] (hh : ∀ d : K, Red O (d*7) 0 → Red O (d*a) 0) :
    (7:K)⁻¹*a ∈ O := by
  by_contra hn
  have ha : a ≠ 0 := fun hz => hn (by rw [hz,mul_zero]; exact O.zero_mem)
  have hu := Red.reciprocal hn
  rw [mul_inv_rev,inv_inv] at hu
  have ht := hh _ hu
  rw [inv_mul_cancel₀ ha] at ht
  exact one_ne_zero ((Red.one O).unique ht)

namespace Fine

variable [CharZero K] [CharP (ResidueField O) 7]
  (pr : Profile O f g h r t l w v z c e W) (sol : Solid O r c)
  (hb : Bands O (Good.dilate v⁻¹ w) β) (s : sample O v z h 7⁻¹ x)

omit [CharP (ResidueField O) 7] in
include s in
theorem sample.shrink (hd : Red O (d*7) 0) : sample O v z h d (fun _ => 0) := by
  intro i hi
  have he := hd.mul (s _ hi)
  rwa [← mul_assoc, mul_assoc d (7:K),mul_inv_cancel₀ (by norm_num : (7:K) ≠ 0),
    mul_one,zero_mul] at he

include pr sol hb s

theorem sample.first : Cong7 O (front v h 1) (front v w 1) := by
  have ht := pr.stage.roots
  refine Cong7.make (ht.large.coeff _).mem (test_seven fun d hd => ?_)
  have obs := (s.shrink hd).observed pr sol hb
  have hq := Window.triangular pr sol hb hd (fun _ hi hj => obs.differences pr sol hi hj)
    1 (by decide) (by decide)
  have hw := hb.first (by simp [coeff_dilate,ht.w0]) (by decide : 1 < 7)
  have hu := hq.sub (hw.scale hd)
  rwa [← mul_sub,sub_sub_sub_cancel_right,sub_zero] at hu

theorem sample.outer_linear : v⁻¹*(7⁻¹*l.coeff 1) ∈ O := by
  have ht := pr.stage.roots
  have hh := (s.first pr sol hb).elim
  rw [front,front,coeff_dilate,coeff_dilate,ht.product.coeff (by decide : 1 < 55),mul_coeff_one,
    ht.l0,ht.w0,one_mul,mul_one,pow_one,add_mul,add_sub_cancel_left] at hh
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hh

theorem sample.slope : Cong7 O (front v h 1) (2*β) := by
  have ht := pr.stage.roots
  exact (s.first pr sol hb).trans (by
    simpa [band] using hb.first (by simp [coeff_dilate,ht.w0]) (by decide : 1 < 7))

end Fine

end Short

end J2.ThreeNinetyOne.Eleven
