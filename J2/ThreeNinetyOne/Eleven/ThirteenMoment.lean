module

public import J2.ThreeNinetyOne.Eleven.ThirteenCycle
import J2.Good.Primitive

/-! # The central coefficients of the translated cube at order fourteen -/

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

variable {δ : K} {S T P Q R : ResidueField O}

theorem mixed (hf : RedPoly O f F) (hg : RedPoly O g 0) :
    ∃ r, RedPoly O r 0 ∧ (f+g)^7 = f^7+g^7+7*r := by
  have hr := ((hf.mul hg).mul (hf.add hg)).mul
    ((((hf.pow 2).add (hf.mul hg)).add (hg.pow 2)).pow 2)
  rw [mul_zero,zero_mul,zero_mul] at hr
  exact ⟨_,hr,by ring⟩

variable [CharP (ResidueField O) 7]

theorem root (y : Setup O f g h u v z c e U V Z) :
    ∃ r, Agree 49 h r ∧ RedPoly O r (L 1^40) ∧ r.natDegree ≤ 48 := by
  obtain ⟨r,_,_,ha,hr⟩ := Twin.integral y.root
  refine ⟨r,ha,RedPoly.of_coeff ?_,hr⟩
  intro i
  by_cases hi : i < 49
  · rw [← ha.coeff hi,lin_coeff,one_pow,mul_one,CharP.natCast_eq_natCast_mod _ 7]
    simpa only [shape,entry,ite_eq_left hi,binom_eq,Int.cast_natCast] using y.root i (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (hr.trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt ((lin_degree 1 40).trans_lt (by omega))]
  exact Red.zero O

theorem source (y : Setup O f g h u v z c e U V Z) :
    RedPoly O f (L 1^13) ∧ RedPoly O g (L 1^4) := by
  obtain ⟨r,ha,hr,_⟩ := root y
  have hx := high_unit (linear_zero (1:ResidueField O))
  constructor
  · apply inherit_red (y.df.trans_lt (by decide)) ((lin_degree _ 13).trans_lt (by decide))
      (hr.pow 4) (y.fourth.symm.trans (ha.pow 4))
    rw [← pow_mul,show 40*4 = 13+49*3 from rfl,pow_add,pow_mul _ 49]
    simpa only [one_pow,mul_one] using (Agree.refl _).mul (hx.pow 3).symm
  apply inherit_red (y.dg.trans_lt (by decide)) ((lin_degree _ 4).trans_lt (by decide))
    (hr.pow 5) (y.fifth.symm.trans (ha.pow 5))
  rw [← pow_mul,show 40*5 = 4+49*4 from rfl,pow_add,pow_mul _ 49]
  simpa only [one_pow,mul_one] using (Agree.refl _).mul (hx.pow 4).symm

theorem expand (y : Setup O f g h u v z c e U V Z) (ha : Agree 49 h r)
    (hr : RedPoly O r (L 1^40)) (hδ : Red O (δ^14*7) D)
    (hd : RedPoly O (C (δ^2)*(r-L 1^40)) H) :
    ∃ w, RedPoly O w (L 1^4*(H^7 + C D*(5*L 1^35*carry (X^7)))) ∧
      Agree 49 (C (δ^14)*(f^3-g*L 1^35)) w := by
  have hx := (red_line (Red.one O)).pow 40
  have ht := hr.sub hx
  rw [sub_self] at ht
  obtain ⟨t,ht,he⟩ := mixed hx ht
  rw [add_sub_cancel,← pow_mul,show 40*7 = 280 from rfl] at he
  obtain ⟨w,hw,hb⟩ := to_forty O
  have hy := (source y).2.mul ((hd.pow 7).add (hδ.const.mul (hw.add ht)))
  rw [add_zero] at hy
  refine ⟨_,hy,?_⟩
  have h7 := (ha.pow 7).trans (show Agree 49 (r^7)
      (L 1^35+7*w+(r-L 1^40)^7+7*t) by
    rw [he]
    exact (hb.add (Agree.refl _)).add (Agree.refl _))
  have hg := (origin y).trans ((Agree.refl g).mul h7)
  apply ((Agree.refl (C (δ^14))).mul (hg.sub (Agree.refl (g*L 1^35)))).trans
  apply Agree.of_coeff
  intro i _
  apply congrArg (fun p : K[X] => p.coeff i)
  simp only [map_mul,map_pow,map_ofNat]
  ring

theorem moments (y : Setup O f g h u v z c e U V Z) (ha : Agree 49 h r)
    (hr : RedPoly O r (L 1^40)) (hδ : Red O (δ^14*7) D)
    (hd : RedPoly O (C (δ^2)*(r-L 1^40)) (ray S T A B Q))
    (hj : 18 ≤ j) (hj' : j < 35) :
    Red O (δ^14*(shift f^3).coeff j) ((cycle X S T A B D).coeff j) := by
  obtain ⟨hf,hg⟩ := source y
  have hp := (hf.pow 3).sub (hg.mul ((red_line (Red.one O)).pow 35))
  rw [← pow_mul,← pow_add,show 13*3 = 4+35 from rfl,sub_self] at hp
  have df : (f^3-g*L 1^35).natDegree ≤ 66 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · rw [natDegree_pow]
      have := y.df
      omega
    exact natDegree_mul_le.trans ((Nat.add_le_add y.dg (lin_degree _ _)).trans (by decide))
  obtain ⟨w,hw,he⟩ := expand y ha hr hδ hd
  have hc := transfer hp df hδ hw he (cyclic _ _ _ _ _ _).symm (degree_cycle ..) hj
    (hj'.trans (by decide))
  rw [shift_sub,shift_pow,shift_mul,shift_pow,shift_line,coeff_sub,coeff_mul_X_pow',
    ite_eq_right (by omega),sub_zero,shift_cycle] at hc
  exact hc

end Fold

end Thirteen

end J2.ThreeNinetyOne.Eleven
