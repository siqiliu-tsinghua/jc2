module

public import J2.ThreeNinetyOne.Eleven.Thirteen98
public import J2.ThreeNinetyOne.Eleven.ThirteenTranslate
public import J2.ThreeNinetyOne.Eleven.SepticExtend

/-! # The leading source and its value divided by forty-nine -/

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

def charge (f g : K[X]) := (f^5-g^4).coeff 49

theorem exact_charge (df : f.natDegree ≤ 22) (dg : g.natDegree ≤ 27)
    (hh : h.coeff 0 = 1) (hf : Agree 49 (h^4) f) (hg : Agree 49 (h^5) g) :
    theta 5 4 f g = C (49*charge f g)*X^49 := by
  have hd : X^49 ∣ f^5-g^4 := by
    have he := hf.symm.pow 5
    rw [← pow_mul,show 4*5 = 5*4 from rfl,pow_mul] at he
    exact he.trans (hg.pow 4)
  obtain ⟨a,ht⟩ := Thirteen.top df dg hf hg
  have ha := congrArg (fun r : K[X] => r.coeff (0+49)) (Thirteen.differentiated ht)
  have h₁ : f.coeff 0 = 1 := by
    rw [← hf.coeff (by decide),coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hh,one_pow]
  have h₂ : g.coeff 0 = 1 := by
    rw [← hg.coeff (by decide),coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hh,one_pow]
  have h₃ : (GD.radial g).coeff 0 = 0 := by simp [radial_coeff]
  simp only [radial_coeff,coeff_add,coeff_C_mul,coeff_X_pow_mul,coeff_ofNat_mul] at ha
  rw [zero_add,Thirteen.first_coeff hd,Thirteen.first_coeff hd] at ha
  rw [coeff_zero_eq_eval_zero] at h₁ h₂ h₃
  simp only [coeff_zero_eq_eval_zero,eval_mul,eval_pow,h₁,h₂,h₃,one_pow,
    mul_zero,mul_one,add_zero,Nat.cast_ofNat] at ha
  rw [ht,charge,ha]

/-- The original common-source rows with an affine choice of velocities. -/
structure Source (O : ValuationSubring K) (f g h : K[X]) (v z c e : K) : Prop where
  sys : Simultaneous h v z c e
  df : f.natDegree ≤ 22
  dg : g.natDegree ≤ 27
  fourth : Agree 49 (h^4) f
  fifth : Agree 49 (h^5) g
  small : RedPoly O f (L 1^7)
  large : RedPoly O g (L 1^21)

variable [CharP (ResidueField O) 7]

theorem charge_red (hf : RedPoly O f (L 1^7)) (hg : RedPoly O g (L 1^21)) :
    Red O (charge f g) (-1) := by
  have hr := ((hf.pow 5).sub (hg.pow 4)).coeff 49
  rw [← pow_mul,← pow_mul,show 7*5 = 35 from rfl,show 21*4 = 35+49 from rfl,
    pow_add,show L (1:ResidueField O)^49 = 1+X^49 by
      simp only [Good.linear,map_one,one_mul,show 49 = 7^2 from rfl,
        add_pow_char_pow _ _ 2 (p:=7),one_pow],
    mul_add,mul_one,← sub_sub,sub_self,zero_sub,coeff_neg,coeff_mul_X_pow',
    ite_eq_left le_rfl,Nat.sub_self,lin_coeff] at hr
  simpa [charge] using hr

theorem source [CharZero K] (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^7) : ∃ h c e, Source O f g h (v/u) (z/u^2) c e := by
  obtain ⟨r,c,e,hr,hs⟩ := simultaneous x
  have hx := high_unit (linear_zero (1:ResidueField O))
  have hh : Agree 49 H (L 1^14) := root_shape (tall:=false) x hf
  have hg : RedPoly O g (L 1^21) := by
    apply Thirteen.Fold.inherit_red (x.dg.trans_lt (by decide)) ((lin_degree _ 21).trans_lt (by decide))
      (x.root.pow 5) x.fifth.symm
    apply Agree.symm
    apply (hh.pow 5).trans
    rw [← pow_mul,show 14*5 = 21+49 from rfl,pow_add]
    simpa only [mul_one] using (Agree.refl _).mul hx
  exact ⟨r,c,e,hs,x.df,x.dg,(hr.symm.pow 4).trans x.fourth,(hr.symm.pow 5).trans x.fifth,
    hf ▸ x.small,hg⟩

omit [CharP (ResidueField O) 7] in
theorem Source.top (x : Source O f g h v z c e) :
    theta 5 4 f g = C (49*charge f g)*X^49 :=
  exact_charge x.df x.dg x.sys.one x.fourth x.fifth

end Short

end J2.ThreeNinetyOne.Eleven
