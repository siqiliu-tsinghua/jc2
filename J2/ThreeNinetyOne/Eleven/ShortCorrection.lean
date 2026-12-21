module

public import J2.ThreeNinetyOne.Eleven.ShortMod

/-! # The correction to the outer fourth root repeats after seven places -/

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
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

namespace Correction

def delta (l : K[X]) := C (7:K)⁻¹*(l-shell K)

theorem comparison [CharZero K] (hs : Mod7 O 49 l (shell K)) (he : Agree 55 (l^4) r) :
    Mod7 O 49 (C (7:K)⁻¹*((1+X^7)*(r-shell K^4))) (4*delta l) := by
  have ht : Mod7 O 49 (delta l) (delta l) := by
    intro i hi
    rw [delta,coeff_C_mul,coeff_sub]
    exact Cong7.refl (hs i hi).elim
  have hu := Mod7.refl (n:=49) (Inner.shell_red O)
  have hh := (((Mod7.refl ((RedPoly.one O).add ((RedPoly.var O).pow 7))).mul
    (hs.add hu)).mul ((hs.pow 2).add (hu.pow 2))).mul ht
  rw [show (1+X^7:K[X])*(shell K+shell K)*(shell K^2+shell K^2) =
      4*(1+X^7)^7 by unfold shell; ring,
    show (1+X^7:K[X])*(l+shell K)*(l^2+shell K^2)*delta l =
      C (7:K)⁻¹*((1+X^7)*(l^4-shell K^4)) by unfold delta; ring] at hh
  have h₄ : Mod7 O 49 4 4 := by
    simpa only [map_ofNat] using Mod7.refl (n:=49) (Red.ofNat O 4).const
  have hq := (h₄.mul (Mod7.power O)).mul ht
  rw [mul_one] at hq
  have hg := (Agree.refl (C (7:K)⁻¹)).mul
    ((Agree.refl (1+X^7)).mul (he.sub (Agree.refl (shell K^4))))
  intro i hi
  rw [← hg.coeff (by omega : i < 55)]
  exact (hh.trans hq) i hi

theorem off (hi : ¬7 ∣ i) : (shell K).coeff i = 0 ∧ (shell K^4).coeff i = 0 := by
  have he (n : ℕ) : ((1+X^7:K[X])^n).coeff i = 0 := by
    rw [add_pow,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k _
    rw [one_pow,one_mul,← pow_mul]
    rw [coeff_mul_natCast,coeff_X_pow,ite_eq_right (by intro h; exact hi ⟨_,h⟩),zero_mul]
  rw [shell,← pow_mul]
  exact ⟨he _,he _⟩

variable [CharZero K] [CharP (ResidueField O) 7]
  (hs : Mod7 O 49 l (shell K)) (he : Agree 55 (l^4) r)
include hs he

theorem off_row (hi : ¬7 ∣ i) (hj : i < 49) :
    Cong7 O (7⁻¹*(l.coeff i)) (7⁻¹*((r.coeff i + back 7 r.coeff i)/4)) := by
  have hu := (comparison hs he i hj).symm
  rw [delta,coeff_ofNat_mul,coeff_C_mul,coeff_sub,(off hi).1,sub_zero,
    coeff_C_mul,add_mul,one_mul,coeff_add,coeff_X_pow_mul',coeff_sub,(off hi).2,sub_zero] at hu
  have hh : (if 7 ≤ i then (r-shell K^4).coeff (i-7) else 0) = back 7 r.coeff i := by
    unfold back
    split
    · rw [coeff_sub,(off (by omega : ¬7 ∣ i-7)).2,sub_zero]
    simp
  rw [hh] at hu
  have hn := (Red.ofNat O 4).inv (char_ne 4 (by decide))
  convert (Cong7.refl hn.mem).mul hu using 1 <;> field_simp

theorem copied (hr : r.natDegree ≤ 7) (hi : 0 < i) (hj : i < 7) :
    Cong7 O (7⁻¹*l.coeff (7+i)) (7⁻¹*l.coeff i) := by
  have ha := off_row hs he (by omega : ¬ 7 ∣ 7+i) (by omega)
  have hb := off_row hs he (by omega : ¬ 7 ∣ i) (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < 7+i),zero_add,
    back,ite_eq_left (by omega),Nat.add_sub_cancel_left] at ha
  rw [back,ite_eq_right (by omega),Nat.cast_zero,add_zero] at hb
  exact ha.trans hb.symm

end Correction

end Short

end J2.ThreeNinetyOne.Eleven
