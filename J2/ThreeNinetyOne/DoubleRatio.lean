module

public import J2.ThreeNinetyOne.Seventh
public import J2.Good.Horner
public import J2.Good.Valuation

/-! # Two orbits of double roots cannot meet the clock ratio -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Seventh
open Polynomial

variable {K : Type*} [Field K]
    {a b : K}

open Good IsLocalRing Check

section
variable {L : Type*} [Field L] [CharP L 11] {x y : L}

theorem eleven : (11:L) = 0 := by
  rw [← Nat.cast_ofNat,CharP.cast_eq_zero_iff L 11]

/-- In characteristic 11 cubing is injective on the weights.
Here we exhibit its inverse on the five roots explicitly. -/
def recover (t : L) := -1 - 3*t + 3*t^2 - t*t^2 + 4*(t^2)^2

set_option maxHeartbeats 900000 in
theorem cube (hx : doubleEq x = 0) : doubleWt x = recover ((doubleWt x)^3) := by
  have hp := eleven (L := L)
  unfold doubleEq at hx
  have hf : 4*x^5-5*x^4+2*x^3+5*x^2-3*x+2 = 0 := by
    linear_combination hx + (15*x^4-268*x^3+2380*x^2-10773*x+19807)*hp
  have hv : doubleWt x = x^4+x^3-2*x^2-5*x+1 := by
    unfold doubleWt
    linear_combination (-3*x^3+37*x^2-215*x+484)*hp
  have hg : (doubleWt x)^3 = -2*x^4-5*x^3+5*x^2-5*x-5 := by
    rw [hv]
    linear_combination (3*x^7-x^6+2*x^5+x^4+4*x^3-x^2+5*x+3)*hf +
      (-x^12+2*x^11-2*x^10-3*x^9-2*x^8+6*x^7+8*x^6-3*x^5-13*x^4-9*x^3+6*x^2-x)*hp
  have hh : (-2*x^4-5*x^3+5*x^2-5*x-5)^2 = 2*x^4-2*x^2+x+5 := by
    linear_combination (x^3-2*x^2+x-1)*hf +
      (3*x^7-x^6-2*x^5+9*x^4-x^3-x^2+4*x+2)*hp
  rw [recover,hg,hh,hv]
  linear_combination (-5*x^3+5*x^2+x-5)*hf +
    (-5*x^7+7*x^6+2*x^5-19*x^4+2*x^3+13*x^2-10*x-13)*hp

theorem incompatible (hx : doubleEq x = 0) (hy : doubleEq y = 0)
    (h : 9*doubleWt x^2 + 31*doubleWt x*doubleWt y + 9*doubleWt y^2 = 0) : False := by
  have hp := eleven (L := L)
  have hq : doubleWt x^2 + doubleWt x*doubleWt y + doubleWt y^2 = 0 := by
    linear_combination 5*h - (4*doubleWt x^2+14*doubleWt x*doubleWt y+4*doubleWt y^2)*hp
  have he : doubleWt x^3 = doubleWt y^3 := by linear_combination (doubleWt x-doubleWt y)*hq
  have hv : doubleWt x = doubleWt y := (cube hx).trans ((congrArg recover he).trans (cube hy).symm)
  rw [← hv] at hq
  have hn : doubleWt x = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination 4*hq - doubleWt x^2*hp
  have ht := cube hx
  rw [hn] at ht
  simp [recover] at ht
end

private def terms : List ℤ := [-217875,118500,-26175,2950,-170,4]

private def weights : List ℤ := [5325,-2370,405,-32,1]

private theorem term_eq (x : K) : Horner.val x terms = doubleEq x := by
  norm_num [terms,Horner.val,doubleEq]
  ring

private theorem wt_eq (x : K) : Horner.val x weights = doubleWt x := by
  norm_num [weights,Horner.val,doubleWt]
  ring

theorem reduce (O : ValuationSubring K) [CharP (ResidueField O) 11] (hx : doubleEq a = 0) :
    ∃ x : ResidueField O, doubleEq x = 0 ∧ Red O (doubleWt a) (doubleWt x) := by
  have hl : Horner.val (0 : ResidueField O) terms.reverse ≠ 0 := by
    change ((4:ℤ) : ResidueField O)+0*_ ≠ 0
    norm_num only [zero_mul,add_zero,Int.cast_ofNat]
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 11]
    decide
  obtain ⟨x,hx,he⟩ := Horner.reduce_root ((term_eq a).trans hx) hl
  refine ⟨x,by rwa [term_eq] at he,?_⟩
  rw [← wt_eq,← wt_eq]
  exact Horner.red hx _

theorem no_ratio [CharZero K] (ha : doubleEq a = 0) (hb : doubleEq b = 0)
    (h : 9*doubleWt a^2 + 31*doubleWt a*doubleWt b + 9*doubleWt b^2 = 0) : False := by
  obtain ⟨O,hO⟩ := over_prime K (by decide : Nat.Prime 11)
  obtain ⟨x,hx,hu⟩ := reduce O ha
  obtain ⟨y,hy,hv⟩ := reduce O hb
  have h9 := Red.nat O 9
  have h31 := Red.nat O 31
  norm_num at h9 h31
  exact incompatible hx hy ((((h9.mul (hu.pow 2)).add
    ((h31.mul hu).mul hv)).add (h9.mul (hv.pow 2))).of_eq_zero h)

end J2.ThreeNinetyOne.Seventh
