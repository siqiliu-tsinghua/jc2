module

public import J2.ThreeNinetyOne.Eleven.SepticJoint

/-! # Reduction of the coupled coefficients with independent denominators -/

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

def delta (K : Type*) [Field K] (i : ℕ) : K := if i = 0 then 1 else 0

theorem conv_delta (r : ℕ → K) (i : ℕ) : conv (delta K) r i = r i := by
  simp [conv,acc_sum,atIndex_eq,delta,ite_mul]

theorem conv_scale (s r : ℕ → K) (a : K) (i : ℕ) :
    conv s (fun j => a*r j) i = a*conv s r i := by
  rw [conv,conv,acc_sum,acc_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [atIndex_eq]
  ring

variable {r s : ℕ → K} {R S : ℕ → ResidueField O}

theorem flat_conv (hh : Match (Red O) 6 h.coeff (delta (ResidueField O)))
    (hr : ∀ j < 6, Red O (a*r j) (R j)) (hi : i < 6) :
    Red O (a*conv h.coeff r i) (R i) := by
  have he := (residue_rules O).times hh
    (show Match (Red O) 6 (fun j => a*r j) R from hr) i hi
  rwa [conv_delta,conv_scale] at he

theorem flat_joint [CharP (ResidueField O) 7]
    (hh : Match (Red O) 6 h.coeff (delta (ResidueField O))) (hv : Red O v 0)
    (hr : ∀ j < 6, Red O (a*r j) (R j)) (hs : ∀ j < 6, Red O (a*s j) (S j))
    (hi : i < 6) (he : combine h.coeff r s 1 v i = 0) :
    S i + 2*i*R i = 0 := by
  have ht := (flat_conv hh hs hi).add ((Red.nat O 72).mul
    (((Red.nat O i).mul (flat_conv hh hr hi)).add
      ((hv.mul (Red.nat O (i-1))).mul (flat_conv hh hr (by omega : i-1 < 6)))))
  have hn : (72:ResidueField O) = 2 := by
    have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
    linear_combination 10 * h₇
  simp only [Nat.cast_ofNat,hn,zero_mul,add_zero,← mul_assoc] at ht
  apply ht.of_eq_zero
  unfold combine at he
  linear_combination a*he

/-- The two normalized columns may have used different denominators.
The last six equations use a multiple common to both. -/
theorem joint (x : Simultaneous h v z c e)
    (hh : Match (Red O) 6 h.coeff (delta (ResidueField O))) (hv : Red O v 0)
    (hr : ∀ i < 16, Red O (a*row2 h.coeff 1 v z c i) (R i))
    (hs : ∀ i < 15, Red O (b*row3 h.coeff 1 v z e i) (S i))
    (hu : Red O u A) (hw : Red O d B) (he : u*a = d*b)
    [CharP (ResidueField O) 7] (hi : i < 6) :
    B*S (9+i)+2*i*(A*R (10+i)) = 0 := by
  refine flat_joint (a:=u*a) (R:=fun j => A*R (10+j)) (S:=fun j => B*S (9+j))
    hh hv ?_ ?_ hi (x.six i hi)
  · intro j hj
    rw [mul_assoc]
    exact hu.mul (hr _ (by omega))
  intro j hj
  rw [he,mul_assoc]
  exact hw.mul (hs _ (by omega))

end Joint

end Septic

end J2.ThreeNinetyOne.Eleven
