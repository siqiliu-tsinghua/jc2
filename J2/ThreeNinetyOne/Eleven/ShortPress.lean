module

public import J2.ThreeNinetyOne.Eleven.ShortNonzero
public import J2.Good.Contract

/-! # Dividing the logarithmic equation before contraction -/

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

namespace Press

theorem source_eq (he : theta 5 4 f g = C (7*a)*X^49) :
    5*GD.radial (f*g^2) = 7*(2*(GD.radial g*f*g)+C a*X^49*g) := by
  simp only [theta,GD.radial,Nat.cast_ofNat,map_mul,map_ofNat,derivative_mul,derivative_pow] at *
  norm_num
  linear_combination g*he

theorem divide [CharZero K] [CharP (ResidueField O) 7]
    (hf : RedPoly O f F) (hg : RedPoly O g G) (he : 5*GD.radial f = 7*g) :
    GD.radial F = 0 ∧ 5*GD.radial (contract 7 F) = contract 7 G := by
  constructor
  · have he' := ((RedPoly.ofNat O 5).mul ((RedPoly.var O).mul hf.deriv)).eq
      ((RedPoly.ofNat O 7).mul hg) he
    have hz : (7:Polynomial (ResidueField O)) = 0 := CharP.cast_eq_zero _ 7
    have hn : (5:Polynomial (ResidueField O)) ≠ 0 :=
      fun h => (by decide : ¬ 7 ∣ 5) ((CharP.cast_eq_zero_iff (Polynomial (ResidueField O)) 7 5).mp h)
    rw [hz,zero_mul] at he'
    exact (mul_eq_zero.mp he').resolve_left hn
  ext i
  have hh := congrArg (fun r : K[X] => r.coeff (i*7)) he
  simp only [coeff_ofNat_mul,radial_coeff,Nat.cast_mul,Nat.cast_ofNat] at hh
  rw [coeff_ofNat_mul,radial_coeff,coeff_contract (by decide),coeff_contract (by decide)]
  apply ((Red.ofNat O 5).mul ((Red.nat O i).mul (hf.coeff (i*7)))).eq (hg.coeff (i*7))
  apply mul_left_cancel₀ (by norm_num : (7:K) ≠ 0)
  linear_combination hh

theorem equation [CharZero K] [CharP (ResidueField O) 7] (hf : RedPoly O f F)
    (hg : RedPoly O g G) (ha : Red O a A) (he : theta 5 4 f g = C (7*a)*X^49) :
    GD.radial (F*G^2) = 0 ∧
      5*GD.radial (contract 7 (F*G^2)) = contract 7 (2*(GD.radial G*F*G)+C A*X^49*G) :=
  divide (hf.mul (hg.pow 2))
    (((RedPoly.ofNat O 2).mul ((((RedPoly.var O).mul hg.deriv).mul hf).mul hg)).add
      ((ha.const.mul ((RedPoly.var O).pow 49)).mul hg)) (source_eq he)

theorem seventh [IsAlgClosed K] [CharP K 7] (he : GD.radial f = 0) : ∃ h, f = h^7 := by
  have hd := (mul_eq_zero.mp he).resolve_left X_ne_zero
  have hs : Function.Surjective (frobenius K 7) := fun x =>
    IsAlgClosed.exists_pow_nat_eq x (by decide)
  obtain ⟨h,hh⟩ := Polynomial.map_surjective (frobenius K 7) hs (contract 7 f)
  refine ⟨h,?_⟩
  rw [← map_frobenius_expand,map_expand,hh,expand_contract 7 hd (by decide)]

theorem radial_seven [CharP K 7] (f : K[X]) (i : ℕ) :
    GD.radial (X^(i*7)*f) = X^(i*7)*GD.radial f := by
  have h : derivative ((X^i:K[X])^7) = 0 := by
    rw [derivative_pow,C_eq_natCast,CharP.cast_eq_zero K[X] 7,zero_mul,zero_mul]
  rw [pow_mul,GD.radial,derivative_mul,h,GD.radial]
  ring

theorem extract [IsAlgClosed K] [CharP K 7] (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1)
    (df : f.natDegree ≤ 15) (dg : g.natDegree ≤ 6)
    (he : GD.radial (X^7*f*(X^21*g)^2) = 0) :
    ∃ h, f*g^2 = h^7 ∧ h.coeff 0 = 1 ∧ h.natDegree ≤ 3 := by
  rw [show X^7*f*(X^21*g)^2 = X^(7*7)*(f*g^2) by ring,radial_seven] at he
  obtain ⟨h,hh⟩ := seventh ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ X_ne_zero))
  refine ⟨h,hh,?_,?_⟩
  · have ht := congrArg (eval 0) hh
    rw [eval_mul,eval_pow,eval_pow,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero,hf,hg,one_pow,mul_one] at ht
    apply (frobenius K 7).injective
    rw [map_one,frobenius_def,← ht]
  have hd := natDegree_mul_le (p := f) (q := g^2)
  rw [hh,natDegree_pow,natDegree_pow] at hd
  omega

end Press

theorem Frame.equation [CharZero K] [CharP (ResidueField O) 7]
    (fr : Frame O f g δ P Q D) (y : Source O f g h v z c e) :
    let F := X^7*P
    let G := X^21*Q
    GD.radial (F*G^2) = 0 ∧
      5*GD.radial (contract 7 (F*G^2)) = contract 7 (2*(GD.radial G*F*G)+C (-D)*X^49*G) := by
  have ha := fr.seven.mul (charge_red y.small y.large)
  rw [mul_neg_one] at ha
  apply Press.equation fr.left fr.right ha
  rw [y.scaled fr.nz]
  congr 2
  ring

end Short

end J2.ThreeNinetyOne.Eleven
