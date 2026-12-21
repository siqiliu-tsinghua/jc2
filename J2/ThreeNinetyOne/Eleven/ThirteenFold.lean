module

public import J2.ThreeNinetyOne.Eleven.ThirteenCoupling
import J2.ThreeNinetyOne.Eleven.SeventhJets

/-! # The first correction to the forty-ninth power in translated coordinates -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent DoubleMinus
namespace Fold
local notation "L" => Good.linear

/-- The integral correction to the seventh power of a binomial. -/
def carry (g : K[X]) := g + 3*g^2 + 5*g^3 + 5*g^4 + 3*g^5 + g^6

theorem carry_eq (g : K[X]) : (1+g)^7 = 1+g^7+7*carry g := by
  unfold carry
  ring

theorem carry_red (hg : RedPoly O g G) : RedPoly O (carry g) (carry G) :=
  ((((hg.add ((RedPoly.ofNat O 3).mul (hg.pow 2))).add ((RedPoly.ofNat O 5).mul
    (hg.pow 3))).add ((RedPoly.ofNat O 5).mul (hg.pow 4))).add
      ((RedPoly.ofNat O 3).mul (hg.pow 5))).add (hg.pow 6)

theorem origin (y : Setup O f g h u v z c e U V Z) :
    Agree 49 (f^3) (g*h^7) := by
  apply (y.fourth.symm.pow 3).trans
  rw [show (h^4)^3 = h^5*h^7 by ring]
  exact y.fifth.mul (Agree.refl _)

variable [CharP (ResidueField O) 7]

theorem seven (O : ValuationSubring K) [CharP (ResidueField O) 7] :
    RedPoly O 7 0 := by
  rw [← show (7:Polynomial (ResidueField O)) = 0 from CharP.cast_eq_zero _ 7]
  exact RedPoly.ofNat O 7

theorem binomial (O : ValuationSubring K) [CharP (ResidueField O) 7] :
    ∃ w, RedPoly O w (carry (X^7)) ∧ L 1^49 = 1+X^49+7*w := by
  have hp := carry_red (RedPoly.var O)
  have hq := (RedPoly.one O).add ((RedPoly.var O).pow 7)
  have h₇ := seven O
  have hr := h₇.mul hp
  rw [zero_mul] at hr
  obtain ⟨w,hw,he⟩ := DoublePlus.taylor hq hr 7
  have ht := (carry_red ((RedPoly.var O).pow 7)).add
    (h₇.mul ((((hq.pow 6).mul hp).add ((hp.pow 2).mul hw))))
  rw [zero_mul,add_zero] at ht
  refine ⟨_,ht,?_⟩
  rw [linear,map_one,one_mul,show 49 = 7*7 from rfl,pow_mul (1+X:K[X]),carry_eq,he,
    carry_eq (X^7)]
  norm_num
  ring

theorem to_forty (O : ValuationSubring K) [CharP (ResidueField O) 7] :
    ∃ w, RedPoly O w (5*L 1^35*carry (X^7)) ∧
      Agree 49 (L 1^280) (L 1^35+7*w) := by
  obtain ⟨r,hr,he⟩ := binomial O
  have h₇ := seven O
  have hs := h₇.mul hr
  rw [zero_mul] at hs
  obtain ⟨t,ht,he'⟩ := DoublePlus.taylor (RedPoly.one O) hs 5
  have hg := ((red_line (Red.one O)).pow 35).mul
    (((RedPoly.ofNat O 5).mul hr).add (h₇.mul ((hr.pow 2).mul ht)))
  rw [zero_mul,add_zero,mul_left_comm _ (5:Polynomial (ResidueField O)),
    ← mul_assoc (5:Polynomial (ResidueField O))] at hg
  refine ⟨_,hg,?_⟩
  have ha : Agree 49 (L 1^49) (1+7*r) := by
    rw [Agree,he,show 1+X^49+7*r-(1+7*r) = X^49 by ring]
  rw [show 280 = 35+49*5 from rfl,pow_add,pow_mul _ 49]
  apply ((Agree.refl _).mul (ha.pow 5)).trans
  rw [he']
  norm_num
  convert Agree.refl (L 1^35 + 7 * (L 1^35*(5*r+7*(r^2*t)))) using 1
  ring

end Fold

end Thirteen

end J2.ThreeNinetyOne.Eleven
