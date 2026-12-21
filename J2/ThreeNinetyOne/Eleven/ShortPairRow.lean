module

public import J2.ThreeNinetyOne.Eleven.ShortStretch

/-! # The first twelve entries of the inner second response modulo seven -/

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

namespace PairRow

def model (x y : K) (i : ℕ) := (if i < 7 then 1 else y)*band (1+x) (i%7)

def small (x z : K) : ℕ → K
  | 2 => 3*x-3*z
  | 3 => 2*x^3-2*x^2-2*x*z+3*x-2*z
  | 4 => (1+x)^2*z
  | _ => 0

def expected (x y z : K) (i : ℕ) := (if i < 7 then 1 else y)*small x z (i%7)

def remainder (x y z : K) : ℕ → K
  | 0 => 0
  | 1 => 0
  | 2 => -570624*x^2 + 226779*x - 12051*z - 1323648
  | 3 => -416366*x^3 - 189586*x^2 - 19282*x*z - 1906725*x - 19282*z - 2133504
  | 4 => -7231*x^2*z - 809856*x^2 - 14462*x*z - 1619712*x - 7231*z - 809856
  | 5 => 0
  | 6 => 0
  | 7 => -932064*y
  | 8 => -3173664*x*y - 4864416*y
  | 9 => -1962144*x^2*y - 10256997*x*y + 4821*y*z - 8526240*y
  | 10 => 433714*x^3*y - 3649330*x^2*y + 14462*x*y*z - 9756741*x*y + 14462*y*z - 5673696*y
  | 11 => 9641*x^2*y*z - 1079808*x^2*y + 19282*x*y*z - 2159616*x*y + 9641*y*z - 1079808*y
  | _ => 0

set_option maxHeartbeats 1000000 in
theorem equation (x y z : K) (hi : i < 12) :
    6*low2 (model x y) 1 1 z i = expected x y z i + 7*remainder x y z i := by
  interval_cases i <;> norm_num [low2,peel,back,force2,move,model,band,remainder,expected,small] <;> ring
  all_goals simp

variable {x y : K}

set_option maxHeartbeats 900000 in
theorem reduce (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O) (hi : i < 12) :
    Cong7 O (6*low2 (model x y) 1 1 z i) (expected x y z i) := by
  refine ⟨?_,_,?_,equation _ _ _ hi⟩
  all_goals
    interval_cases i <;> norm_num [expected,small,remainder]
    all_goals repeat' first
      | assumption | exact O.one_mem
      | apply add_mem | apply sub_mem | apply mul_mem | apply neg_mem | apply pow_mem
      | exact (Red.ofNat O _).mem

theorem match_model (hb : Bands O w β) (hw : w.coeff 0 = 1) :
    Match (Cong7 O) 12 w.coeff (model (β-1) (w.coeff 7)) := by
  intro i hi
  have hm := hb.coeff (i/7) (i%7) (by omega) (by omega)
  rw [Nat.div_add_mod] at hm
  unfold model
  rw [add_sub_cancel]
  split
  · simpa only [show i/7=0 by omega,mul_zero,hw] using hm
  simpa only [show i/7=1 by omega,mul_one] using hm

theorem compute (hb : Bands O w β) (hw : w.coeff 0 = 1)
    (hu : RedPoly O w W) (hz : z ∈ O) (hi : i < 12) :
    Cong7 O (6*low2 w.coeff 1 1 z i) (expected (β-1) (w.coeff 7) z i) := by
  have ho : Cong7 O 1 1 := .refl O.one_mem
  have hl := (Cong7.rules O).second (by decide : 1 < 12)
    (match_model hb hw) ho ho (Cong7.refl hz) i hi
  exact ((Cong7.refl (Red.ofNat O 6).mem).mul hl).trans
    (reduce (sub_mem hb.root.mem O.one_mem) (hu.coeff _).mem hz hi)

end PairRow

end Short

end J2.ThreeNinetyOne.Eleven
