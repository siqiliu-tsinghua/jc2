module

public import J2.ThreeNinetyOne.Eleven.CentralValues

/-! # A reference polynomial through order forty-nine -/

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


def delta (b c : K) := firstPoly K+part b c+7*secondPoly K

def reference (b c : K) := L 1^3+7*delta b c

def prediction (n : ℕ) (b c : K) :=
  let A := L (1:K)^3
  A^n+7*n*A^(n-1)*(firstPoly K+part b c)+
    49*(n*A^(n-1)*secondPoly K+(n.choose 2:K[X])*A^(n-2)*firstPoly K^2)

theorem prediction_coeff (n i : ℕ) (b c : K) :
    (prediction n b c).coeff i =
      (value n i:K)+7*((leftCoeff n i:K)*b+(rightCoeff n i:K)*c) := by
  have he : L (1:K)^(3*(n-1))*part b c =
      C b*(L 1^(3*(n-1)+1)*X^2)+C c*(L 1^(3*(n-1))*X^3) := by
    rw [part_form,pow_succ]
    ring
  have ht : prediction n b c =
      L 1^(3*n)+C (7*(n:K))*(L 1^(3*(n-1))*firstPoly K+L 1^(3*(n-1))*part b c)+
        C 49*(C (n:K)*(L 1^(3*(n-1))*secondPoly K)+
          C (n.choose 2:K)*(L 1^(3*(n-2))*firstPoly K^2)) := by
    simp only [prediction,pow_mul,map_mul,map_natCast,map_ofNat]
    ring
  rw [ht,he]
  simp only [coeff_add,coeff_C_mul,offset_coeff,first_coeff,next_coeff,square_coeff,
    lin_coeff,one_pow,mul_one,value,leftCoeff,rightCoeff,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,← binom_eq]
  ring

theorem reference_eq [CharZero K] (p q : K) :
    reference (7⁻¹*p-4) (7⁻¹*q-3) = cubic p q+7*correction K+49*secondPoly K := by
  have he : C (7:K)⁻¹*7 = (1:K[X]) := by
    rw [← map_ofNat C 7,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  simp only [reference,delta,firstPoly,part_form,cubic,map_sub,map_mul,map_ofNat]
  linear_combination (C p*L 1*X^2+C q*X^3)*he

theorem reference_degree (p q : K) : (reference p q).natDegree ≤ 27 := by
  have hc := correction_degree (K:=K)
  have hd := second_degree (K:=K)
  simp only [reference,delta,firstPoly,part_form,linear]
  compute_degree; omega

theorem reference_low [CharZero K] (p q : K) :
    Agree 4 (reference (7⁻¹*p-4) (7⁻¹*q-3)) (cubic p q) := by
  rw [Agree,reference_eq,show cubic p q+7*correction K+49*secondPoly K-cubic p q =
    7*correction K+49*secondPoly K by ring]
  exact dvd_add (dvd_mul_of_dvd_right correction_low _) (dvd_mul_of_dvd_right second_low _)

theorem first_red (O : ValuationSubring K) :
    RedPoly O (firstPoly K) (firstPoly (ResidueField O)) := by
  have hl := red_line (Red.one O)
  have hx := RedPoly.var O
  have hr := ((RedPoly.ofNat O 2).mul (hx.pow 7)).add (hx.pow 14)
  have hf := (((Red.ofNat O 4).const.mul hl).mul (hx.pow 2)).add
    ((Red.ofNat O 3).const.mul (hx.pow 3))
  simp only [firstPoly,part_form,correction]
  exact hf.add ((hl.pow 3).mul (hr.add (hx.pow 21)))

theorem second_red (O : ValuationSubring K) :
    RedPoly O (secondPoly K) (secondPoly (ResidueField O)) := by
  let u : O[X] := ∑ i ∈ Finset.range 28, C (secondCoeff i:O)*X^i
  refine ⟨u,?_,?_⟩ <;> simp [u,secondPoly,Polynomial.map_sum]

variable [CharP (ResidueField O) 7]

theorem delta_red (hb : Red O b 0) (hc : Red O c 0) :
    RedPoly O (delta b c) (firstPoly (ResidueField O)) := by
  have h₇ : (7:Polynomial (ResidueField O)) = 0 := by exact_mod_cast CharP.cast_eq_zero _ 7
  simpa only [delta,h₇,zero_mul,add_zero] using
    ((first_red O).add (part_red hb hc)).add ((RedPoly.ofNat O 7).mul (second_red O))

theorem ref_tail (hb : Red O b 0) (hc : Red O c 0) :
    RedPoly O (7*delta b c) 0 := by
  have h₇ : (7:Polynomial (ResidueField O)) = 0 := by exact_mod_cast CharP.cast_eq_zero _ 7
  simpa only [h₇,zero_mul] using (RedPoly.ofNat O 7).mul (delta_red hb hc)

theorem ref_red (hb : Red O b 0) (hc : Red O c 0) :
    RedPoly O (reference b c) (L 1^3) := by
  simpa only [reference,add_zero] using ((red_line (Red.one O)).pow 3).add (ref_tail hb hc)

theorem ref_approx [CharZero K] (hb : Red O b 0) (hc : Red O c 0) (n : ℕ) :
    RedPoly O (C (49:K)⁻¹*(reference b c^n-prediction n b c)) 0 := by
  obtain ⟨w,hw,he⟩ := taylor ((red_line (Red.one O)).pow 3) (ref_tail hb hc) n
  have hl := red_line (Red.one O)
  have hh := (((delta_red hb hc).pow 2).mul hw).sub
    (((RedPoly.nat O (n.choose 2)).mul ((hl.pow 3).pow (n-2))).mul ((first_red O).pow 2))
  rw [mul_comm _ ((n.choose 2:Polynomial (ResidueField O))*_),sub_self] at hh
  have h₄ : C (49:K)⁻¹*49 = (1:K[X]) := by
    rw [← map_ofNat C 49,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  convert hh using 1
  rw [reference,he]
  simp only [prediction,delta]
  linear_combination ((firstPoly K+part b c+7*secondPoly K)^2*w-
    (n.choose 2:K[X])*(L 1^3)^(n-2)*firstPoly K^2)*h₄

end DoublePlus

end J2.ThreeNinetyOne.Eleven
