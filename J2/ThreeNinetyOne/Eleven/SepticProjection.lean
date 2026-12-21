module

public import J2.ThreeNinetyOne.Eleven.SepticJointReduction

/-! # Subtracting the first three entries of each response -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Joint

section Form
variable {R : Type*} [NatCast R] [Add R] [Sub R] [Mul R]

def lead2 (p w z : R) : ℕ → R
  | 0 => ((3:ℕ):R)*p*w + ((4:ℕ):R)*z + ((4:ℕ):R)*w*w
  | 1 => ((2:ℕ):R)*p*p*p + ((6:ℕ):R)*p*p*w + ((5:ℕ):R)*p*z + ((6:ℕ):R)*p*w*w
  | 2 => p*p*z
  | _ => ((0:ℕ):R)

def lead3 (p w z : R) : ℕ → R
  | 0 => ((5:ℕ):R)*p*p*p + ((5:ℕ):R)*p*z + ((6:ℕ):R)*p*w*w +
         ((6:ℕ):R)*z*w + ((3:ℕ):R)*w*w*w
  | 1 => ((5:ℕ):R)*p*p*z + ((4:ℕ):R)*p*w*z
  | 2 => ((5:ℕ):R)*p*p*w*z
  | _ => ((0:ℕ):R)

def spread (y : R) (r : ℕ → R) (i : ℕ) : R :=
  if i < 3 then r i else if 7 ≤ i ∧ i < 10 then ((6:ℕ):R)*r (i-7)
  else if 14 ≤ i ∧ i < 17 then (((1:ℕ):R)+y)*r (i-14) else ((0:ℕ):R)

def clean2 (f : ℕ → R) (p y v z : R) (i : ℕ) :=
  low2 f ((1:ℕ):R) v z (2+i) - ((37*38:ℕ):R)*spread y (lead2 p v z) i

def clean3 (f : ℕ → R) (p y v z : R) (i : ℕ) :=
  low3 f ((1:ℕ):R) v z (3+i) - ((31*32*33:ℕ):R)*spread y (lead3 p v z) i
end Form

def strip (r : ℕ → K) (i : ℕ) := r i - spread 0 r i

variable {r s : ℕ → K} {R S : ℕ → ResidueField O}

theorem remove (hn : 3 ≤ n) (hy : Red O q 0)
    (hz : ∀ i < 3, r i = 0)
    (hr : ∀ i < n, Red O (a*(r i - spread q s i)) (R i)) :
    (∀ i < 3, Red O (a*s i) (-R i)) ∧
    ∀ i < n, Red O (a*r i) (strip R i) := by
  have h₀ (i : ℕ) (hi : i < 3) : Red O (a*s i) (-R i) := by
    simpa only [hz i hi,spread,ite_eq_left hi,zero_sub,mul_neg,neg_neg] using
      (hr i (hi.trans_le hn)).neg
  refine ⟨h₀,fun i hi => ?_⟩
  have h₁ : Red O (a*spread q s i) (-spread 0 R i) := by
    unfold spread
    split
    · exact h₀ i (by omega)
    split
    · rw [mul_left_comm]
      simpa only [mul_neg] using (Red.nat O 6).mul (h₀ (i-7) (by omega))
    split
    · rw [mul_left_comm]
      simpa only [mul_neg] using ((Red.nat O 1).add hy).mul (h₀ (i-14) (by omega))
    simp only [Nat.cast_zero,mul_zero,neg_zero]
    exact Red.zero O
  have he := (hr i hi).add h₁
  rwa [mul_sub,sub_add_cancel,← sub_eq_add_neg] at he

variable [CharZero K] [CharP (ResidueField O) 7]

theorem project2 (x : Simultaneous h v z c e)
    (hy : Red O q 0) (ha : Red O a A) (hb : Red O (a*c) B)
    (hl : ∀ i < 16, Red O (d*clean2 h.coeff p q v z i) (R i))
    (hu : ∀ i < 16, Red O (d*high2 h.coeff i) (S i)) :
    let r i := A*(6*R i)-B*S i
    (∀ i < 3, Red O (d*a*lead2 p v z i) (-r i)) ∧
    ∀ i < 16, Red O (d*a*row2 h.coeff 1 v z c i) (strip r i) := by
  refine remove (by decide) hy (fun i hi => x.two i (by omega)) ?_
  intro i hi
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  have h₆ : Red O (1/(37*38)) 6 := by
    have hh := (Red.nat O (37*38)).inv (show ((37*38:ℕ):ResidueField O) ≠ 0 by
      push_cast
      intro h
      have he : (1:ResidueField O) = 0 := by linear_combination 6*h-1205*h₇
      exact one_ne_zero he)
    push_cast at hh
    have ht : ((37:ResidueField O)*38)⁻¹ = 6 := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination 1205*h₇
    rw [one_div,← ht]
    norm_num
    rw [one_div]
    exact hh
  convert (ha.mul (h₆.mul (hl i hi))).sub (hb.mul (hu i hi)) using 1
  unfold row2 clean2
  push_cast
  ring

theorem project3 (x : Simultaneous h v z c e)
    (hy : Red O q 0) (ha : Red O a A) (hb : Red O (a*e) B)
    (hl : ∀ i < 15, Red O (d*clean3 h.coeff p q v z i) (R i))
    (hu : ∀ i < 15, Red O (d*high3 h.coeff i) (S i)) :
    let r i := A*(2*R i)-B*S i
    (∀ i < 3, Red O (d*a*lead3 p v z i) (-r i)) ∧
    ∀ i < 15, Red O (d*a*row3 h.coeff 1 v z e i) (strip r i) := by
  refine remove (by decide) hy (fun i hi => x.three i (by omega)) ?_
  intro i hi
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  have h₆ : Red O (1/(31*32*33)) 2 := by
    have hh := (Red.nat O (31*32*33)).inv (show ((31*32*33:ℕ):ResidueField O) ≠ 0 by
      push_cast
      intro h
      have he : (1:ResidueField O) = 0 := by linear_combination 2*h-9353*h₇
      exact one_ne_zero he)
    push_cast at hh
    have ht : ((31:ResidueField O)*32*33)⁻¹ = 2 := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination 9353*h₇
    rw [one_div,← ht]
    norm_num
    rw [one_div]
    exact hh
  convert (ha.mul (h₆.mul (hl i hi))).sub (hb.mul (hu i hi)) using 1
  unfold row3 clean3
  push_cast
  ring

end Joint

end Septic

end J2.ThreeNinetyOne.Eleven
