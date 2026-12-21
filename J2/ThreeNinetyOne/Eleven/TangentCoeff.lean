module

public import J2.ThreeNinetyOne.Eleven.TangentRules
public import J2.ThreeNinetyOne.Eleven.SecondDrift

/-! # Interpreting the finite coefficient operations on polynomials -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

namespace Tangent

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open GD

theorem acc_sum (g : ℕ → K) (n : ℕ) : acc g n = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc,Finset.sum_range_succ,ih]

theorem conv_eq (f g : K[X]) : conv f.coeff g.coeff = (f*g).coeff := by
  funext i
  rw [conv,acc_sum,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => f.coeff j*g.coeff k)]
  simp only [atIndex_eq]

theorem der_eq (f : K[X]) : der f.coeff = (GD.radial f).coeff := by
  funext i
  rw [der,radial_coeff]

theorem back_eq (k : ℕ) (f : K[X]) : back k f.coeff = (X^k*f).coeff := by
  funext i
  simp only [back,coeff_X_pow_mul',Nat.cast_zero]

theorem pow4_eq (f : K[X]) : pow4 f.coeff = (f^4).coeff := by
  rw [pow4,conv_eq,conv_eq,show f*f*(f*f) = f^4 by ring]

theorem pow6_eq (f : K[X]) : pow6 f.coeff = (f^6).coeff := by
  rw [pow6,pow4_eq,conv_eq,conv_eq,show f^4*(f*f) = f^6 by ring]

theorem move_eq (k : ℕ) (u v : K) (h : K[X]) :
    move k u v h.coeff = (drift 6 k u v h).coeff := by
  funext i
  cases i with
  | zero => rw [drift_zero]; norm_num [move,back]
  | succ i =>
    rw [drift_next]
    simp only [move,back,Nat.le_add_left,↓reduceIte,Nat.add_sub_cancel,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ring

theorem diff_coeff (k i : ℕ) (h : K[X]) :
    (X^k*(GD.radial h-5*h)).coeff i =
      ((i:K)-((k:K)+5))*back k h.coeff i := by
  rw [coeff_X_pow_mul',back]
  split
  next hi =>
    rw [coeff_sub,radial_coeff,← map_ofNat C 5,coeff_C_mul,Nat.cast_sub hi]
    ring
  simp

theorem force2_eq (h : K[X]) (u v z : K) (i : ℕ) :
    force2 h.coeff u v z i = -(secondDrive h u v z).coeff i := by
  rw [force2,secondDrive,drive₂,coeff_sub,coeff_C_mul,move_eq,move_eq,diff_coeff]
  norm_num
  ring

theorem force3_eq (h : K[X]) (u v z : K) (i : ℕ) :
    force3 h.coeff u v z i = 6*(thirdDrive h u v z).coeff i := by
  have hg (g : K[X]) : (5*C u+4*C v*X)*g = C (5*u)*g+C (4*v)*(X^1*g) := by
    simp only [map_mul,map_ofNat]
    ring
  simp only [force3,move_eq,thirdDrive,drive₃]
  rw [hg,coeff_sub,coeff_sub,coeff_sub,coeff_add,coeff_C_mul,
    coeff_C_mul,coeff_C_mul,coeff_C_mul,diff_coeff,back_eq,back_eq]
  push_cast
  ring

theorem high2_eq (h : K[X]) (i : ℕ) : high2 h.coeff i = lastColumn h i := by
  simp only [high2,acc_sum,lastColumn,far,upper,pow6_eq,der_eq,conv_eq,← pow_succ,show 6+1 = (7:ℕ) from rfl]

theorem meanAux_eq (hh : h.coeff 0 = 1) (ht : Agree 6 (t*h) (-drift 6 1 u v h))
    (hi : i < 6) (hk : i < k) : meanAux h.coeff u v k i = t.coeff i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have hl := ht.coeff hi
    rw [coeff_neg,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l => t.coeff j*h.coeff l),
      Finset.sum_range_succ,Nat.sub_self,hh,mul_one] at hl
    simp only [meanAux,move_eq,acc_sum]
    have he : (∑ j ∈ Finset.range i, h.coeff (i-j)*atIndex (meanAux h.coeff u v k) j) =
        ∑ j ∈ Finset.range i, t.coeff j*h.coeff (i-j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have := Finset.mem_range.mp hj
      rw [atIndex_eq,ih (by omega) (by omega),mul_comm]
    rw [he,Nat.cast_zero]
    linear_combination -hl

theorem eq_rules (K : Type*) [Field K] : Rules (Eq : K → K → Prop) :=
  ⟨fun _ => rfl,fun h h' => congrArg₂ (·+·) h h',
    fun h h' => congrArg₂ (·-·) h h',fun h h' => congrArg₂ (·*·) h h'⟩

theorem mean_eq (hh : h.coeff 0 = 1) (hm : MeanAt h u v z) : meanSlot h.coeff u v z = 0 := by
  obtain ⟨t,ht,hz⟩ := hm
  have ha : Match Eq 6 (meanAux h.coeff u v 6) t.coeff :=
    fun _ hi => meanAux_eq hh ht hi hi
  let a := meanAux h.coeff u v 6
  let b (j : ℕ) := conv a a j - (if j = 2 then z else ((0:ℕ):K))
  have hb : Match Eq 6 b (weight t z).coeff := by
    intro i hi
    have he := (eq_rules K).times ha ha i hi
    rw [conv_eq] at he
    change conv (meanAux h.coeff u v 6) (meanAux h.coeff u v 6) i - _ = _
    rw [he,weight,pow_two,coeff_sub,coeff_C_mul,coeff_X_pow]
    simp
  have hd : Match Eq 6 (fun j => b j-der b j) (weight t z-GD.radial (weight t z)).coeff := by
    intro i hi
    have he := (eq_rules K).derivative hb i hi
    rw [der_eq] at he
    simp only [coeff_sub,he,hb i hi]
  have hg := (eq_rules K).times ((eq_rules K).times ha
    ((eq_rules K).times ((eq_rules K).times hb hb) hb)) hd 5 (by decide)
  rw [conv_eq,conv_eq,conv_eq,conv_eq,← pow_two,← pow_succ] at hg
  exact hg.trans hz

end Tangent

end J2.ThreeNinetyOne.Eleven
