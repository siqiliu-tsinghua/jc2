module

public import J2.ThreeNinetyOne.Eleven.ShortCode

/-! # Verification of the twelve coefficient rows -/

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

open Septic.Test
namespace Solve

def point (g r : K[X]) (v z a : K) : ℕ → K
  | 2 => 5*g.coeff 1
  | 3 => v
  | 5 => g.coeff 2
  | 7 => r.coeff 3
  | 11 => z
  | 13 => a
  | 17 => r.coeff 1
  | 19 => r.coeff 2
  | 23 => g.coeff 3
  | 29 => g.coeff 4
  | 31 => g.coeff 5
  | 37 => g.coeff 6
  | _ => 0

variable [CharP K 7] (s : Core g r w v z a)
include s

local notation "ξ" => point g r v z a

theorem right_ok : Match (holds ξ) n right g.coeff := by
  intro i _
  by_cases hi : i ≤ 6
  · interval_cases i
    · rw [s.one]; rw [← Nat.cast_one (R:=K)]; exact (rules ξ).num 1
    · have hh := (rules ξ).mul ((rules ξ).num 3) (var_ok ξ Nat.prime_two)
      have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
      rw [show ((3:ℕ):K)*ξ 2 = g.coeff 1 by
        change ((3:ℕ):K)*(5*g.coeff 1) = _
        push_cast
        linear_combination 2*g.coeff 1*h₇] at hh
      exact hh
    · exact var_ok ξ (by decide : Nat.Prime 5)
    · exact var_ok ξ (by decide : Nat.Prime 23)
    · exact var_ok ξ (by decide : Nat.Prime 29)
    · exact var_ok ξ (by decide : Nat.Prime 31)
    exact var_ok ξ (by decide : Nat.Prime 37)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 7 ≤ i)
  rw [coeff_eq_zero_of_natDegree_lt (s.dg.trans_lt (by omega))]
  rw [← Nat.cast_zero (R:=K)]; exact (rules ξ).num 0

omit [CharP K 7] in
theorem cubic_ok : Match (holds ξ) n cubic r.coeff := by
  intro i _
  by_cases hi : i ≤ 3
  · interval_cases i
    · rw [s.unit]; rw [← Nat.cast_one (R:=K)]; exact (rules ξ).num 1
    · exact var_ok ξ (by decide : Nat.Prime 17)
    · exact var_ok ξ (by decide : Nat.Prime 19)
    exact var_ok ξ (by decide : Nat.Prime 7)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ i)
  rw [coeff_eq_zero_of_natDegree_lt (s.dr.trans_lt (by omega))]
  rw [← Nat.cast_zero (R:=K)]; exact (rules ξ).num 0

theorem equation_ok (i : ℕ) : holds ξ (equation i) 0 := by
  have T := rules ξ
  have hg := right_ok (n:=i+1) s
  have hr := cubic_ok (n:=i+1) s
  have hi : i < i+1 := Nat.lt_succ_self _
  have he : holds ξ (var 13) a := var_ok ξ (by decide : Nat.Prime 13)
  have hx := T.sub (T.mul (T.num 5) (T.times (T.derivative hr) hg i hi))
    (T.add (T.mul (T.num 2) (T.times hr (T.derivative hg) i hi)) (T.mul he (T.shift 3 hg i hi)))
  have ht := congrArg (fun p => p.coeff i) s.eqn
  simp only [mul_assoc,coeff_ofNat_mul,coeff_add,coeff_C_mul] at ht
  simp only [der_eq,conv_eq,back_eq,Nat.cast_ofNat,ht,sub_self] at hx
  unfold equation
  simpa only [Nat.cast_ofNat] using hx

theorem cube_ok : Match (holds ξ) 7 cube w.coeff := by
  have hr := right_ok (n:=7) s
  have ht := (rules ξ).times ((rules ξ).times hr hr) hr
  rw [conv_eq,conv_eq,show g*g*g=g^3 by ring] at ht
  intro i hi
  rw [s.cube.coeff hi]
  exact ht i hi

theorem row_ok (hi : i < 12) : Check.eval ξ (row i) = 0 := by
  rw [row]
  split
  · exact equation_ok s _
  have hv : holds ξ (var 3) v := var_ok ξ Nat.prime_three
  have hz : holds ξ (var 11) z := var_ok ξ (by decide : Nat.Prime 11)
  have hh := (rules ξ).second (by decide) (cube_ok s) ((rules ξ).num 1) hv hz
    (2+(i-9)) (by omega)
  rw [Nat.cast_one,s.low _ (by omega)] at hh
  exact hh

theorem system_ok {ps : List Check.Sum} (hh : check ps = true) : Check.Zeroes ξ ps := by
  rw [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hh
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
  have hk : i < 12 := hh.1 ▸ hi
  have ht := Check.eval_modZero (σ:=ξ) (hh.2 _ (List.mem_range.mpr hk))
  rwa [Check.eval_minus,row_ok s hk,List.getElem?_eq_getElem hi,Option.getD_some,zero_sub,
    neg_eq_zero] at ht

end Solve

end Short

end J2.ThreeNinetyOne.Eleven
