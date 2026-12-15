module

public import J2.LightEight.Read

/-! # The four normalized rows of the four probe factors -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin

def affine (A B : K[X]) := vertical A-x K^1*vertical B

theorem bar_eq (b w : K) : bar b w = affine (X-C w) (C b) := by
  rw [affine,bar,map_sub,vertical_X,vertical_C,vertical_C,pow_one,mul_comm]

theorem pair_eq (a c u : K) :
    pair a c u = affine (X^2-C (c+u)*X) (C a*(X-C u)) := by
  rw [pair,bar,bar,affine]
  simp only [map_mul,map_pow,map_add,map_zero,map_sub,vertical_C,vertical_X,pow_one]
  ring

theorem coeff_affine (A B : K[X]) (i : ℕ) :
    coeffX (affine A B) i = (if i = 0 then A else 0)-(if i = 1 then B else 0) := by
  rw [affine,coeffX_sub,coeffX_vertical,coeffX_x_vertical]

def leftJet (E : K[X]) : Four K := ⟨1,-(span K*E),0,0⟩
def rightJet (Z : K[X]) (b : K) : Four K := ⟨Z,-(span K^2*C b),0,0⟩
def fixedJet (Z : K[X]) : Four K := ⟨Z,0,0,0⟩
def corrected (E Z : K[X]) (b t : K) : Four K :=
  ⟨Z,-(span K*E*Z)-span K^2*C b-span K*C t,span K^3*E*C b,0⟩

theorem left_exp (hu : c+u = 1) (ha : C a*(X-C u) = C β*E) :
    Expansion β (pair a c u) 1 (leftJet E) := by
  rw [pair_eq,hu,map_one,one_mul,show (X:K[X])^2-X = span K by rw [span]; ring,ha]
  constructor <;> rw [coeff_affine] <;> norm_num [leftJet]; ring

theorem right_exp (w : K) (hb : b = β*d) :
    Expansion β (bar b w) 0 (rightJet (X-C w) d) := by
  rw [bar_eq,hb,map_mul]
  constructor <;> rw [coeff_affine] <;> norm_num [rightJet]; ring

theorem fixed_exp (w β : K) : Expansion β (bar 0 w) 0 (fixedJet (X-C w)) := by
  rw [bar_eq,map_zero]
  constructor <;> rw [coeff_affine] <;> norm_num [fixedJet]

theorem corrected_exp (w : K) (hu : c+u = 1) (ha : C a*(X-C u) = C β*E)
    (hb : b = β*d) (ht : τ = β*t) :
    Expansion β (extra a b c u w τ 0) 1 (corrected E (X-C w) d t) := by
  have h := (left_exp hu ha).mul (right_exp w hb)
  have hτ : MvPolynomial.C τ*x K = x K^1*vertical (C (β*t)) := by
    rw [ht,pow_one,vertical_C,mul_comm]
  rw [extra,hτ,map_zero,sub_zero]
  constructor <;> rw [coeffX_sub,coeffX_x_vertical]
  · simpa [Four.mul,corrected,leftJet,rightJet] using h.zero
  · rw [mul_sub,h.one]
    norm_num [Four.mul,corrected,leftJet,rightJet]; ring
  · norm_num only [show (2:ℕ) ≠ 1 from by decide,ite_false,sub_zero]
    rw [h.two]
    simp only [Four.mul,corrected,leftJet,rightJet]; ring
  · norm_num
    simpa [Four.mul,corrected,leftJet,rightJet] using h.three

end J2.LightEight
