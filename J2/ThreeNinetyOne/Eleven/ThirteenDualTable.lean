module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualRules
public import J2.ThreeNinetyOne.Eleven.ThirteenDualCross

/-! # Evaluate the checked reference in the valued field -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven
namespace Dual

variable {ξ : Point K}

def ref (ξ : Point K) (i : ℕ) := Seven.coeffs ξ (root i)
def approx (ξ : Point K) := Seven.coeffs ξ speed
def out (ξ : Point K) (i : ℕ) := Seven.coeffs ξ (rhs i)

set_option maxHeartbeats 1200000 in
theorem checked (hi : i < 60) : Checked root speed rhs i := by
  by_cases hi5 : i < 5
  · exact check_5 ⟨i,hi5⟩
  by_cases hi11 : i < 11
  · simpa only [show i-5+5 = i by omega] using check_11 ⟨i-5,by omega⟩
  by_cases hi17 : i < 17
  · simpa only [show i-11+11 = i by omega] using check_17 ⟨i-11,by omega⟩
  by_cases hi23 : i < 23
  · simpa only [show i-17+17 = i by omega] using check_23 ⟨i-17,by omega⟩
  by_cases hi26 : i < 26
  · simpa only [show i-23+23 = i by omega] using check_26 ⟨i-23,by omega⟩
  by_cases hi30 : i < 30
  · simpa only [show i-26+26 = i by omega] using check_30 ⟨i-26,by omega⟩
  by_cases hi35 : i < 35
  · simpa only [show i-30+30 = i by omega] using check_35 ⟨i-30,by omega⟩
  by_cases hi37 : i < 37
  · simpa only [show i-35+35 = i by omega] using check_37 ⟨i-35,by omega⟩
  by_cases hi39 : i < 39
  · simpa only [show i-37+37 = i by omega] using check_39 ⟨i-37,by omega⟩
  by_cases hi40 : i < 40
  · simpa only [show i-39+39 = i by omega] using check_40 ⟨i-39,by omega⟩
  by_cases hi42 : i < 42
  · simpa only [show i-40+40 = i by omega] using check_42 ⟨i-40,by omega⟩
  by_cases hi44 : i < 44
  · simpa only [show i-42+42 = i by omega] using check_44 ⟨i-42,by omega⟩
  by_cases hi46 : i < 46
  · simpa only [show i-44+44 = i by omega] using check_46 ⟨i-44,by omega⟩
  by_cases hi48 : i < 48
  · simpa only [show i-46+46 = i by omega] using check_48 ⟨i-46,by omega⟩
  by_cases hi50 : i < 50
  · simpa only [show i-48+48 = i by omega] using check_50 ⟨i-48,by omega⟩
  by_cases hi52 : i < 52
  · simpa only [show i-50+50 = i by omega] using check_52 ⟨i-50,by omega⟩
  by_cases hi54 : i < 54
  · simpa only [show i-52+52 = i by omega] using check_54 ⟨i-52,by omega⟩
  by_cases hi56 : i < 56
  · simpa only [show i-54+54 = i by omega] using check_56 ⟨i-54,by omega⟩
  by_cases hi58 : i < 58
  · simpa only [show i-56+56 = i by omega] using check_58 ⟨i-56,by omega⟩
  by_cases hi59 : i < 59
  · simpa only [show i-58+58 = i by omega] using check_59 ⟨i-58,by omega⟩
  simpa only [show i-59+59 = i by omega] using check_60 ⟨i-59,by omega⟩

theorem left (fr : Bound O ξ d) : Holds fr 1 (put (poles false)) ξ.j := by
  simpa [poles,Seven.coeffs,Point.value] using
    put_ok fr (poles false) (by decide : supported 1 (poles false))

theorem right (fr : Bound O ξ d) : Holds fr 1 (put (poles true)) ξ.k := by
  simpa [poles,Seven.coeffs,Point.value] using
    put_ok fr (poles true) (by decide : supported 1 (poles true))

theorem record (fr : Bound O ξ d) (hi : i < 60) :
    Red O (d*(tests (ref ξ) (approx ξ) ξ.j ξ.k i-out ξ i)) 0 := by
  have hr : Match (Holds fr 0) 49 (fun j => put (root j)) (ref ξ) :=
    fun j hj => put_ok _ _ (heads ⟨j,hj⟩).1
  have h := (pair fr).check hr (put_ok fr speed speed_ok.1) (left fr) (right fr) hi
  exact Dual.read (h.sub (put_ok fr _ (checked hi).1)) (checked hi).2

theorem pivot_zero (fr : Bound O ξ d) (hi : i < 42) :
    Red O (d*main (ref ξ) (approx ξ) 0 ξ.j ξ.k i) 0 := by
  have he := record fr (show i < 60 by omega)
  have hp : rhs i = [] := pivot ⟨i,hi⟩
  simpa only [tests,ite_eq_left hi,Nat.cast_zero,out,hp,Seven.coeffs,sub_zero] using he

theorem mean_zero (fr : Bound O ξ d) (hp : p = ξ.j ∨ p = ξ.k) :
    Red O (d*p*meanSlot (ref ξ) 1 (approx ξ) 0) 0 := by
  rcases hp with rfl|rfl
  · simpa [tests,out,rhs,Seven.coeffs,mul_assoc] using record fr (by decide : 56 < 60)
  simpa [tests,out,rhs,Seven.coeffs,mul_assoc] using record fr (by decide : 57 < 60)

theorem residue (hs : ξ.Small O) :
    Match (Red O) 49 (ref ξ) (shape (ResidueField O)) := by
  intro i hi
  have ht := centre hs (root i)
  rw [show head (root i) = entry i from (heads ⟨i,hi⟩).2] at ht
  exact ht

theorem speed_one (hs : ξ.Small O) : Red O (approx ξ) 1 := by
  simpa only [approx,speed_ok.2,Int.cast_one] using centre hs speed

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
