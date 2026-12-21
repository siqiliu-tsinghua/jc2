module

public import J2.ThreeNinetyOne.Eleven.CentralHigh
public import J2.ThreeNinetyOne.Eleven.CentralRow

/-! # Solving the central equations modulo seven -/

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


variable [CharP (ResidueField O) 7] [CharZero K]

theorem Chart.next_gap (y : Chart O f g p q)
    (hd : Red O (d*7) a) (hP : Red O (d*p) P) (hQ : Red O (d*q) Q)
    (hr : RedPoly O (C (7:K)⁻¹*(g-cubic p q)) (correction _))
    (hi : 47 ≤ i) (hi' : i ≤ 48) :
    Red O (d*(7:K)⁻¹*(cubic p q^481).coeff i) 0 := by
  obtain ⟨u,U,hu,he⟩ := nineteen (O:=O)
  obtain ⟨v,w,V,hv,hw,hh⟩ := high_rest y.large y.left y.right y.dg he
  have hl := derivative_19 hu he
  have hp := (part_scaled hP hQ).mul (part_red y.left y.right)
  rw [mul_zero,mul_assoc,← sq] at hp
  have hg := hd.const.mul hr
  rw [← mul_assoc,← map_mul,mul_assoc d,mul_inv_cancel₀ (by norm_num : (7:K) ≠ 0),
    mul_one] at hg
  have ht := (scale_rest hu hv hw y.left y.right hd hp hg hr).coeff i
  rw [coeff_C_mul,zero_mul,add_zero,coeff_add,top_linear hl hi hi',top_square hi hi',
    add_zero] at ht
  obtain ⟨s,S,hs,hg'⟩ := y.gap
  have hx := hh i hi hi'
  rw [hg'.coeff (by omega : i < 49),coeff_add,
    coeff_eq_zero_of_natDegree_lt (y.df.trans_lt (by omega)),zero_add,← map_ofNat C 343,
    coeff_C_mul] at hx
  have hm := ((hd.mul (red_mod O 7)).mul (hs.coeff i)).sub ht
  rw [show 7%7 = 0 from rfl,Nat.cast_zero,Nat.cast_ofNat,mul_zero,zero_mul,sub_zero,
    show d*7*7*s.coeff i = d*7⁻¹*(343*s.coeff i) by field_simp; ring,hx,
    ← mul_sub,add_sub_cancel_right] at hm
  exact hm

theorem pair_scale [IsAlgClosed K] (O : ValuationSubring K) (p q : K) :
    ∃ d a P Q, Red O (d*7) a ∧ Red O (d*p) P ∧ Red O (d*q) Q ∧
      (a ≠ 0 ∨ P ≠ 0 ∨ Q ≠ 0) := by
  let u : Fin 3 → K := ![7,p,q]
  obtain ⟨d,_,hm,i,hi⟩ := weighted O u (fun _ => 1) (fun _ => Nat.one_pos)
    ⟨0,show (7:K) ≠ 0 by norm_num⟩
  simp only [pow_one] at hm hi
  let v (j : Fin 3) : O := ⟨u j*d,hm j⟩
  have hv (j : Fin 3) : Red O (d*u j) (residue O (v j)) := ⟨_,mul_comm _ _,rfl⟩
  have hn : residue O (v i) ≠ 0 := by
    have he : v i = 1 := Subtype.ext hi
    rw [he,map_one]
    exact one_ne_zero
  refine ⟨_,_,_,_,hv 0,hv 1,hv 2,?_⟩
  fin_cases i
  · exact Or.inl hn
  · exact Or.inr (Or.inl hn)
  exact Or.inr (Or.inr hn)

omit [CharZero K] in
theorem solve_central (ha : a ≠ 0 ∨ P ≠ 0 ∨ Q ≠ 0)
    (h₁ : a+3*P+5*Q = 0) (h₂ : 4*a+4*P+5*Q = 0) :
    a ≠ 0 ∧ P = 4*a ∧ Q = 3*a := by
  have h₇ : (7:ResidueField O) = 0 := by exact_mod_cast CharP.cast_eq_zero _ 7
  have hp : P = 4*a := by linear_combination h₂ - h₁ - a*h₇
  have hq : Q = 3*a := by linear_combination 3*h₁ - 9*hp - (6*a+2*Q)*h₇
  refine ⟨?_,hp,hq⟩
  rintro rfl
  simp [hp,hq] at ha

theorem Chart.central [IsAlgClosed K] (y : Chart O f g p q)
    (x : Basis O t p q E 0 0) (hE : E ≠ 0)
    (hr : RedPoly O (C (7:K)⁻¹*(g-cubic p q)) (correction _)) :
    Red O ((7:K)⁻¹*p) 4 ∧ Red O ((7:K)⁻¹*q) 3 := by
  obtain ⟨d,a,P,Q,hd,hP,hQ,ha⟩ := pair_scale O p q
  have he (i : ℕ) (hi : 47 ≤ i) (hi' : i ≤ 48) :=
    (x.next_row hE y.left y.right hi hi' hd hP hQ).unique (y.next_gap hd hP hQ hr hi hi')
  have h₁ := he 47 (by decide) (by decide)
  have h₂ := he 48 (by decide) (by decide)
  obtain ⟨_,h₃,h₄,h₅,h₆,h₇,h₈⟩ := next_numbers
  simp only [h₃,h₄,h₅,h₆,h₇,h₈,Nat.cast_one,Nat.cast_ofNat,one_mul] at h₁ h₂
  obtain ⟨hn,rfl,rfl⟩ := solve_central ha h₁ h₂
  have hv := hd.inv hn
  have hn' := (mul_ne_zero_iff.mp (hd.ne hn)).1
  constructor
  · convert hv.mul hP using 1 <;> field_simp
  · convert hv.mul hQ using 1 <;> field_simp

end DoublePlus

end J2.ThreeNinetyOne.Eleven
