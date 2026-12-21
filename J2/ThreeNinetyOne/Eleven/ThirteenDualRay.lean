module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualLinear

/-! # The linear term of the reference root and the first cross condition -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Check.Packed Check.LinearMod
namespace Dual

variable {ξ : Point K}

variable {S T Q : ResidueField O} {m : Mon} {τ : Terms}

local notation "L" => Good.linear

def bin (n k i : ℕ) : ℤ := if k ≤ i then DoubleMinus.binom n (i-k) else 0

def marks (i : ℕ) : ℕ → ℤ
  | 0 => bin 38 2 i
  | 1 => bin 39 2 i
  | 2 => bin 40 2 i
  | 3 => bin 40 3 i - bin 40 7 i
  | _ => bin 40 7 i

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem at_root : ∀ i : Fin 49, regular (root i) ∧ ∀ j : Fin 5,
    (mark j (root i)-marks i j) % 7 = 0 := by
  decide +kernel

theorem at_cross :
    regular (rhs 58) ∧ regular (rhs 59) ∧ head (rhs 58) = 0 ∧ head (rhs 59) = 0 ∧
      mark 0 (rhs 58) = 0 ∧ mark 1 (rhs 58) = 0 ∧ mark 2 (rhs 58) = 0 ∧
        mark 3 (rhs 58) = 0 ∧ mark 4 (rhs 58) = 1 := by
  decide +kernel

theorem bin_coeff (a : K) (n k i : ℕ) :
    (C a*X^k*L 1^n).coeff i = bin n k i*a := by
  rw [mul_right_comm,coeff_mul_X_pow',bin,DoubleMinus.binom_eq]
  split
  · rw [coeff_C_mul,lin_coeff,one_pow,mul_one,Int.cast_natCast,mul_comm]
  simp

theorem ray_coeff [CharP K 7] (s t a b q : K) (hi : i < 49) :
    (Fold.ray s t a b (q-b)).coeff i = linearPart (root i) s t a b q := by
  have hm (j) (hj : j < 5) : (mark j (root i) : K) = (marks i j : K) := by
    rw [← sub_eq_zero,← Int.cast_sub,CharP.intCast_eq_zero_iff _ 7]
    exact Int.dvd_of_emod_eq_zero ((at_root ⟨i,hi⟩).2 ⟨j,hj⟩)
  simp only [Fold.ray,coeff_add,bin_coeff,linearPart,hm 0 (by decide),hm 1 (by decide),
    hm 2 (by decide),hm 3 (by decide),hm 4 (by decide),marks,Int.cast_sub]
  ring

theorem root_slot (h₇ : Red O (d*7) 0) (hi : i < 49) :
    Red O (d*((L (1:K)^40).coeff i-entry i)) 0 := by
  rw [lin_coeff,one_pow,mul_one,entry,ite_eq_left hi,DoubleMinus.binom_eq,Int.cast_natCast]
  have he := congrArg (Nat.cast (R:=K)) (Nat.mod_add_div ((40:ℕ).choose i) 7)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he
  convert h₇.mul (Red.nat O ((40:ℕ).choose i/7)) using 1
  · linear_combination d*he.symm
  rw [zero_mul]

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]
    (y : Source O h v z ξ) (pr : Precision O h ξ d) (sc : First O ξ d S T A B Q)
include y pr sc

theorem First.ray (hi : i < 49) :
    Red O (d*(h.coeff i-(L 1^40).coeff i)) ((Fold.ray S T A B (Q-B)).coeff i) := by
  have ht := sc.read y.small (at_root ⟨i,hi⟩).1
  change Red O (d*(ref ξ i-head (root i))) (linearPart (root i) S T A B Q) at ht
  rw [show head (root i) = entry i from (heads ⟨i,hi⟩).2] at ht
  rw [ray_coeff _ _ _ _ _ hi]
  convert ((y.gap pr hi).add ht).sub (root_slot pr.seven hi) using 1 <;> ring

theorem First.q_zero : Q = 0 := by
  obtain ⟨h₁,h₂,e₁,e₂,r₀,r₁,r₂,r₃,r₄⟩ := at_cross
  have ht := sc.read y.small h₁
  have hu := sc.read y.small h₂
  simp only [e₁,Int.cast_zero,sub_zero,linearPart,r₀,r₁,r₂,r₃,r₄,
    Int.cast_one,zero_mul,one_mul,zero_add] at ht
  rw [e₂,Int.cast_zero,sub_zero] at hu
  have hv := (y.velocity.sub (Red.one O)).mul hu
  rw [sub_self,zero_mul] at hv
  have hx := ht.add hv
  rw [add_zero] at hx
  exact hx.eq (y.resonance pr) (by unfold out; ring)

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
