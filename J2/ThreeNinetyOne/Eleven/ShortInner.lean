module

public import J2.ThreeNinetyOne.Eleven.ShortAligned
import J2.ThreeNinetyOne.Eleven.SevenPower

/-! # Discarding high coefficients of the inner factor at the seventh scale -/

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

namespace Inner

def response (w : K[X]) (j : ℕ) := w^6*GD.radial w-C (j:K)*(w^7-1)

theorem above (w : K[X]) (i j : ℕ) :
    (response w j).coeff (39+i) = far w i-j*upper w i := by
  rw [response,coeff_sub,coeff_C_mul,coeff_sub,coeff_one,ite_eq_right (by omega),sub_zero]
  rfl

theorem product (s w : K[X]) (j : ℕ) :
    response (s*w) j = response s j*w^7+(s^7-1)*(w^6*GD.radial w)+response w j := by
  simp only [response,GD.radial,derivative_mul]
  ring

theorem radial_dilate (a : K) (w : K[X]) :
    Good.dilate a (GD.radial w) = GD.radial (Good.dilate a w) := by
  ext i
  rw [coeff_dilate,radial_coeff,radial_coeff,coeff_dilate,mul_assoc]

theorem deep (fr : Frame O f g δ P Q D) (hn : D ≠ 0) (ha : Red O (d*7) A)
    (ht : RedPoly O (Good.dilate δ w) H) (hi : 21 < i) : Red O (d*w.coeff i) 0 := by
  have hu := ((ha.mul (fr.seven.inv hn)).mul (ht.coeff i)).mul (fr.small.pow (i-21))
  rw [zero_pow (show i-21 ≠ 0 by omega),mul_zero,coeff_dilate] at hu
  have hh := fr.nz
  have h₇ : (7:K) ≠ 0 := right_ne_zero_of_mul (fr.seven.ne hn)
  convert hu using 1
  rw [inv_pow,show δ^i = δ^(i-21)*δ^21 by rw [← pow_add,Nat.sub_add_cancel hi.le]]
  field_simp

theorem pure (fr : Frame O f g δ P Q D) (hn : D ≠ 0) (ha : Red O (d*7) A)
    (ht : RedPoly O (Good.dilate δ w) H) (hi : 21 < i) (j : ℕ) :
    Red O (d*(response w j).coeff i) 0 := by
  refine deep (H:=response H j) fr hn ha ?_ hi
  simp only [response,map_sub,map_mul,map_pow,map_one,dilate_C,radial_dilate]
  exact ((ht.pow 6).mul ((RedPoly.var O).mul ht.deriv)).sub
    ((Red.nat O j).const.mul ((ht.pow 7).sub (RedPoly.one O)))

theorem shell_red (O : ValuationSubring K) : RedPoly O (shell K) (shell (ResidueField O)) :=
  ((RedPoly.one O).add ((RedPoly.var O).pow 7)).pow 2

theorem power (ha : Red O (d*7) A) :
    ∃ r F, RedPoly O r F ∧ Agree 49 (C d*((shell K)^7-1)) r := by
  obtain ⟨w,W,hw,he⟩ := DoubleMinus.seventh ((RedPoly.var O).pow 7)
  obtain ⟨s,S,hs,hu⟩ := DoubleMinus.affine_power
    ((RedPoly.one O).add (((RedPoly.var O).pow 7).pow 7)) hw 2
  have ht : (shell K)^7 = (1+X^49)^2+7*s := by
    rw [shell,← pow_mul,mul_comm (2:ℕ),pow_mul,he,hu,← pow_mul]
  refine ⟨_,_,ha.const.mul hs,?_⟩
  rw [ht,map_mul,map_ofNat,Agree]
  exact ⟨C d*(2+X^49),by ring⟩

theorem shell_deriv (ha : Red O (d*7) A) :
    ∃ F, RedPoly O (C d*GD.radial (shell K)) F := by
  have hx := (RedPoly.var O).pow 7
  refine ⟨C A*2*X^7*(1+X^7),?_⟩
  have he := ((ha.const.mul (RedPoly.ofNat O 2)).mul hx).mul ((RedPoly.one O).add hx)
  convert he using 1
  simp only [shell,GD.radial,derivative_pow,map_add,derivative_one,derivative_X,
    Nat.cast_ofNat,map_ofNat,map_mul]
  norm_num
  ring

theorem shell_response (ha : Red O (d*7) A) (j : ℕ) :
    ∃ r F, RedPoly O r F ∧ Agree 49 (C d*response (shell K) j) r := by
  obtain ⟨r,F,hf,he⟩ := power ha
  obtain ⟨G,hg⟩ := shell_deriv ha
  refine ⟨_,_,(((shell_red O).pow 6).mul hg).sub ((Red.nat O j).const.mul hf),?_⟩
  rw [response,mul_sub,mul_left_comm (C d) (_^6),mul_left_comm (C d) (C _)]
  exact (Agree.refl _).sub ((Agree.refl _).mul he)

end Inner

end Short

end J2.ThreeNinetyOne.Eleven
