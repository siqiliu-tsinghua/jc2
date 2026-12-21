module

public import J2.ThreeNinetyOne.Eleven.SeventhJets

/-! # A third order Taylor formula with integral remainder -/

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


theorem taylor_three (hg : RedPoly O g G) (hr : RedPoly O r 0) (n : ℕ) :
    ∃ w, RedPoly O w ((n.choose 3:Polynomial (ResidueField O))*G^(n-3)) ∧
      (g+r)^n = g^n+(n:K[X])*g^(n-1)*r+(n.choose 2:K[X])*g^(n-2)*r^2+r^3*w := by
  induction n with
  | zero =>
    refine ⟨0,?_,?_⟩
    · simpa using (RedPoly.nat O 0)
    simp
  | succ n ih =>
    obtain ⟨w,hw,he⟩ := ih
    have hd := (hw.mul (hg.add hr)).add ((RedPoly.nat O (n.choose 2)).mul (hg.pow (n-2)))
    rw [add_zero] at hd
    refine ⟨w*(g+r)+(n.choose 2:K[X])*g^(n-2),?_,?_⟩
    · convert hd using 1
      rw [show (n+1).choose 3 = n.choose 2+n.choose 3 from Nat.choose_succ_succ _ _,
        Nat.cast_add,show n+1-3 = n-2 by omega]
      match n with
      | 0 | 1 | 2 => norm_num [Nat.choose]
      | n+3 =>
        rw [show n+3-2 = n+1 by omega,show n+3-3 = n by omega,pow_succ]
        ring
    · rw [pow_succ,he,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
        show (n+1).choose 2 = n+n.choose 2 by rw [Nat.choose_succ_succ,Nat.choose_one_right],
        Nat.cast_add,show n+1-2 = n-1 by omega]
      match n with
      | 0 | 1 => simp; ring
      | n+2 =>
        rw [show n+2-1 = n+1 by omega,show n+2-2 = n by omega,
          pow_succ g (n+1),pow_succ g n]
        ring

theorem divided_difference [CharZero K] (h : RedPoly O (C (49:K)⁻¹*(g-f)) R) :
    ∃ r, RedPoly O r R ∧ g = f+49*r := by
  have he : C (49:K)⁻¹*49 = (1:K[X]) := by
    rw [← map_ofNat C 49,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  refine ⟨_,h,?_⟩
  linear_combination (f-g)*he

theorem unscale [CharZero K] (h : RedPoly O r R)
    (he : f-g = 343*r) : RedPoly O (C (343:K)⁻¹*(f-g)) R := by
  have hz : C (343:K)⁻¹*343 = (1:K[X]) := by
    rw [← map_ofNat C 343,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  rwa [he,← mul_assoc,hz,one_mul]

end DoublePlus

end J2.ThreeNinetyOne.Eleven
