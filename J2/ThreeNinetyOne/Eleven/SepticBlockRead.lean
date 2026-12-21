module

public import J2.ThreeNinetyOne.Eleven.SepticBlockTrack
public import J2.ThreeNinetyOne.Eleven.SepticJointReduction
public import J2.ThreeNinetyOne.Eleven.TangentCoeff

/-! # Recovering the three response columns from the projected equations -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed Check.LinearMod

namespace Block

variable {Y : ResidueField O} {δ ρ : K} {x : ℕ → ResidueField O}

def residual (h : K[X]) (p v z ρ : K) (i : ℕ) :=
  low3 h.coeff 1 v z (3+i) / (31*32*33) -
    (7*p^5*(fifth i:K) + 7*p^6*(sixth i:K) + (extra i:K)*ρ)

theorem factorRed [CharP (ResidueField O) 7] (m : ℕ) :
    Red O ((7:K)*m+1) 1 := by
  have h₇ : (7 : ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  simpa only [Nat.cast_ofNat,h₇,zero_mul,zero_add] using
    ((Red.ofNat O 7).mul (Red.nat O m)).add (Red.one O)

variable [CharZero K] [CharP (ResidueField O) 7]
    (y : Deep O h p q v z c e Y) (hr : Scaled O h p q v z c ρ b d x)
    (hc : Series.Control O (point p q v z ρ) Y)

include y hr

omit [CharP (ResidueField O) 7] in
theorem removal (hi : i < 16) :
    Red O (d*((c-6*p^5)*high2 h.coeff i)) (x 1 * (height i:ResidueField O)) := by
  have ha : Red O (d*(7*(c-6*p^5))) (x 1) := hr 1 (by decide)
  convert ha.mul (y.high i hi) using 1
  ring

omit [CharP (ResidueField O) 7] in
theorem origin : Red O (d*source h.coeff p v z 0) 0 := by
  have hr₀ : Red O (d*((c-6*p^5)*high2 h.coeff 0)) 0 := by
    simpa [height] using removal y hr (by decide : 0 < 16)
  have he := y.sys.two 0 (by decide)
  unfold row2 at he
  convert (Red.ofNat O (37*38)).mul hr₀ using 1
  · rw [source,power_eq]
    push_cast
    linear_combination 37*38*d*he
  rw [mul_zero]

include hc

theorem left_red (hi : i < 16) :
    Red O (d*(row2 h.coeff 1 v z c i - (shift i:K)*ρ)) (image x (58+i)) := by
  have he : Red O (d*left h.coeff p v z ρ (7*(c-6*p^5)) i) (image x (58+i)) := by
    simpa only [equations,show ¬58+i < 32 by omega,show ¬58+i < 53 by omega,
      show ¬58+i < 56 by omega,show 58+i ≠ 56 by omega,show 58+i ≠ 57 by omega,
      show 58+i < 74 by omega,↓reduceIte,Nat.add_sub_cancel_left] using
      read y hr hc (show 58+i < 104 by omega)
  have hm : Red O ((6:K)*(37*38)) 1 := by
    convert factorRed (O := O) 1205 using 1
    norm_num
  have ha : Red O (d*(7*(c-6*p^5))) (x 1) := hr 1 (by decide)
  have hf := ((he.add (((Red.ofNat O 6).mul (Red.nat O (repeatAt i))).mul
    (origin y hr))).add ((Red.nat O (height i)).mul ha)).sub (hm.mul (removal y hr hi))
  refine hf.solve hm one_ne_zero ?_ ?_
  · simp only [left,source,power_eq,row2]
    push_cast
    ring
  rw [one_mul,one_mul,mul_zero,add_zero,mul_comm (x 1),add_sub_cancel_right]

theorem middle_red (hi : i < 15) :
    Red O (d*residual h p v z ρ i) (image x (74+i)) := by
  have he : Red O (d*middle h.coeff p v z ρ i) (image x (74+i)) := by
    simpa only [equations,show ¬74+i < 32 by omega,show ¬74+i < 53 by omega,
      show ¬74+i < 56 by omega,show 74+i ≠ 56 by omega,show 74+i ≠ 57 by omega,
      show ¬74+i < 74 by omega,show 74+i < 89 by omega,↓reduceIte,
      Nat.add_sub_cancel_left] using read y hr hc (show 74+i < 104 by omega)
  have hm : Red O ((2:K)*(31*32*33)) 1 := by
    convert factorRed (O := O) 9353 using 1
    norm_num
  refine he.solve hm one_ne_zero ?_ (one_mul _)
  simp only [middle,residual,power_eq]
  push_cast
  ring

theorem right_red (hi : i < 15) :
    Red O (d*(high3 h.coeff i - (fifth i:K)*ρ)) (image x (89+i)) := by
  simpa only [equations,right,show ¬89+i < 32 by omega,show ¬89+i < 53 by omega,
    show ¬89+i < 56 by omega,show 89+i ≠ 56 by omega,show 89+i ≠ 57 by omega,
    show ¬89+i < 74 by omega,show ¬89+i < 89 by omega,↓reduceIte,
    Nat.add_sub_cancel_left] using read y hr hc (show 89+i < 104 by omega)

end Block

end Septic

end J2.ThreeNinetyOne.Eleven
