module

public import J2.ThreeNinetyOne.Eleven.ThirteenScale
public import J2.ThreeNinetyOne.Eleven.SepticJointRules

/-! # A unit in the divided second column of the third response -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Septic
variable [CharP (ResidueField O) 7] (y : Window O h p q d z a b A B D Z)

theorem readings :
    (∀ j : Fin 16, high2 entry j % 7 = 0) ∧
    (∀ j : Fin 15, high3 entry j % 7 = 0) ∧
    pow6 entry 34 % 7 = 0 ∧ pow6 entry 35 % 7 = 6 := by
  decide +kernel

def thirdTerm (f : ℕ → K) :=
  5*f 0*pow6 f 35 + 4*f 1*pow6 f 34

theorem third_eq (f : ℕ → K) : high3 f 1 = 7*thirdTerm f := by
  simp only [high3,acc,thirdTerm]
  norm_num
  ring

theorem castEntry (K : Type*) [Field K] :
    Match (fun i : ℤ => fun a : K => (i:K) = a) 55 entry (shape K) := fun _ _ => rfl

include y

theorem Window.high2_zero (hi : i < 16) : Red O (high2 h.coeff i) 0 := by
  have he := (residue_rules O).extra2 y.root i hi
  have ht : high2 entry i % 7 = 0 := readings.1 ⟨i,hi⟩
  rw [← (cast_rules _).extra2 (castEntry _) i hi,
    CharP.intCast_eq_intCast_mod _ 7,Nat.cast_ofNat,ht,Int.cast_zero] at he
  exact he

theorem Window.high3_zero (hi : i < 15) : Red O (high3 h.coeff i) 0 := by
  have he := (residue_rules O).extra3 y.root i hi
  have ht : high3 entry i % 7 = 0 := readings.2.1 ⟨i,hi⟩
  rw [← (cast_rules _).extra3 (castEntry _) i hi,
    CharP.intCast_eq_intCast_mod _ 7,Nat.cast_ofNat,ht,Int.cast_zero] at he
  exact he

theorem Window.unit3 : Red O (thirdTerm h.coeff) 2 := by
  have ht (i : ℕ) (hi : i < 55) : Red O (pow6 h.coeff i) ((pow6 entry i % 7:ℤ):ResidueField O) := by
    have he := (residue_rules O).sixth y.root i hi
    rw [← (cast_rules _).sixth (castEntry _) i hi,
      CharP.intCast_eq_intCast_mod _ 7,Nat.cast_ofNat] at he
    exact he
  have h₁ := ht 34 (by decide)
  have h₂ := ht 35 (by decide)
  rw [readings.2.2.1,Int.cast_zero] at h₁
  rw [readings.2.2.2,Int.cast_ofNat] at h₂
  rw [thirdTerm,y.one,y.first]
  convert (((Red.ofNat O 5).mul (Red.one O)).mul h₂).add
    (((Red.ofNat O 4).mul (Red.ofNat O 5)).mul h₁) using 1
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  linear_combination -4*h₇

theorem Window.read2 (hi : i < 16) :
    Red O (small2 h.coeff p q d z i) (small2 (shape (ResidueField O)) A B D Z i) := by
  have ht := (residue_rules O).second (by decide) y.root (y.rd.mul y.rp) (y.rd.mul y.rq)
    y.rz (2+i) (by omega)
  simp only [small2,div_eq_mul_inv]
  exact ht.mul (((Red.ofNat O 37).mul (Red.ofNat O 38)).inv (factor_ne _))

theorem Window.read3 (hi : i < 15) :
    Red O (small3 h.coeff p q d z i) (small3 (shape (ResidueField O)) A B D Z i) := by
  have hr : Match (Red O) 49 h.coeff (shape (ResidueField O)) :=
    fun j hj => y.root j (by omega)
  have ht := Single.red_divided hr y.rp y.rq y.rz y.rd (3+i) (by omega)
  have hn : (31*32*33:ResidueField O) ≠ 0 := by
    intro he
    have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
    exact one_ne_zero (α:=ResidueField O) (by linear_combination 2*he - 9353*h₇)
  simp only [small3,div_eq_mul_inv]
  exact ht.mul ((((Red.ofNat O 31).mul (Red.ofNat O 32)).mul (Red.ofNat O 33)).inv hn)

theorem Window.bound3 :
    Red O (7*b) (small3 (shape (ResidueField O)) A B D Z 1 / 2) := by
  have he := y.link.three 1 (by decide)
  rw [rem3,third_eq,sub_eq_zero] at he
  have hn : (2:ResidueField O) ≠ 0 := char_ne 2 (by decide)
  exact (y.read3 (by decide : 1 < 15)).solve y.unit3 hn (by rw [he]; ring)
    (mul_div_cancel₀ _ hn)

end Thirteen

end J2.ThreeNinetyOne.Eleven
