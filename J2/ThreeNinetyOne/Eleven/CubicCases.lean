module

public import J2.ThreeNinetyOne.Eleven.CubicTail

/-! # Initial equations for the normalized cubic -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


structure Chart (O : ValuationSubring K) (f g : K[X]) (p q : K) : Prop where
  df : f.natDegree ≤ 22
  dg : g.natDegree ≤ 27
  large : RedPoly O g (L 1^3)
  left : Red O p 0
  right : Red O q 0
  low : Agree 4 g (cubic p q)
  gap : ∃ w W, RedPoly O w W ∧ Agree 49 (g^481) (f+343*w)

theorem Chart.high (y : Chart O f g p q) (x : Basis O t p q E P Q)
    (hR : RedPoly O (C (t⁻¹^21)*(g-cubic p q)) R)
    (hi : 47 ≤ i) (hi' : i ≤ 48) : Red O (t⁻¹^24*(cubic p q^481).coeff i) 0 := by
  obtain ⟨u,U,hu,he⟩ := nineteen (O:=O)
  obtain ⟨v,w,V,hv,hw,hh⟩ := high_rest y.large y.left y.right y.dg he
  obtain ⟨s,S,hs,ha⟩ := y.gap
  have ht := x.nz
  have hd := (x.small.pow 39).mul ((x.seven.pow 3).mul (hs.coeff i))
  rw [zero_pow (by decide : 39 ≠ 0),zero_mul,
    show t^39*((t⁻¹^21*7)^3*s.coeff i) = t⁻¹^24*(343*s.coeff i) by field_simp; ring] at hd
  have hr := (x.rest_small hu hv hw y.left y.right hR).coeff i
  rw [coeff_C_mul,coeff_zero] at hr
  have hz := hd.sub hr
  rw [sub_zero,← mul_sub] at hz
  have hg := (ha.coeff (by omega : i < 49)).symm.trans (hh i hi hi')
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (y.df.trans_lt (by omega)),zero_add,
    ← map_ofNat C 343,coeff_C_mul] at hg
  rwa [hg,add_sub_cancel_right] at hz

variable [CharP (ResidueField O) 7]

theorem Chart.split (y : Chart O f g p q) (x : Basis O t p q E P Q)
    (hR : RedPoly O (C (t⁻¹^21)*(g-cubic p q)) R) :
    E ≠ 0 ∧ ((P = 0 ∧ Q = 0) ∨ (Q ≠ 0 ∧ (P = 0 ∨ Q^2 = 4*P^3))) := by
  have h₁ := y.high x hR (by decide : 47 ≤ 47) (by decide)
  have h₂ := y.high x hR (by decide : 47 ≤ 48) (by decide)
  apply first_equations x.active
  · have hv := x.small.mul h₁
    have ht := x.nz
    rw [mul_zero,← mul_assoc,show t*t⁻¹^24 = t⁻¹^23 by field_simp] at hv
    exact x.first.unique hv
  have hv := h₁.add h₂
  rw [add_zero,← mul_add] at hv
  exact x.second.unique hv

theorem Chart.restrict [IsAlgClosed K] [CharZero K] (y : Chart O f g p q) :
    ∃ t E P Q R, Basis O t p q E P Q ∧ E ≠ 0 ∧
      RedPoly O (C (7:K)⁻¹*(g-cubic p q)) R ∧
      ((P = 0 ∧ Q = 0) ∨ (Q ≠ 0 ∧ (P = 0 ∨ Q^2 = 4*P^3))) := by
  obtain ⟨t,E,P,Q,x⟩ := basis y.left y.right
  obtain ⟨w,W,hw,he⟩ := y.gap
  obtain ⟨R,hr⟩ := x.bound y.large y.left y.right y.df y.dg y.low he hw
  obtain ⟨hn,hd⟩ := y.split x hr
  have hu := (x.seven.inv hn).const.mul hr
  have ht := x.nz
  rw [← mul_assoc,← map_mul,show (t⁻¹^21*7)⁻¹*t⁻¹^21 = (7:K)⁻¹ by field_simp] at hu
  exact ⟨_,_,_,_,_,x,hn,hu,hd⟩

end DoublePlus

end J2.ThreeNinetyOne.Eleven
