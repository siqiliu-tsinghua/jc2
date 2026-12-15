module

public import J2.DoubleSeven.LastProbe

/-! # Parity around the common center of the two outside groups -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {d l q t v R S : K}
open TwoTwentyEight

namespace Extra

namespace Balanced

def z (K : Type*) [Field K] := axisTerm (1/2:K)
def base (K : Type*) [Field K] := span K+C (1/4:K)
def B (v : K) := base K*(base K+C v)
def M (d : K) := C (-2*d)*base K+C (1/4:K)*span K
def P (R l : K) := C R+C l*span K
def T (S t : K) := C (-2*S)+C t*span K
def G (d R l : K) := M d^2+base K*P R l
def H (d R l S t : K) := M d^3+3*M d*base K*P R l+base K^2*T S t

theorem half : 2*C (1/2:K) = 1 := by
  rw [← map_ofNat (C : K →+* K[X]) 2,← map_mul,show (2:K)*(1/2) = 1 by norm_num,map_one]

theorem chord_eq (d : K) : chord d (-d) = C (-2*d)*z K := by
  simp only [z,axisTerm,chord,map_mul,map_neg,map_ofNat]
  linear_combination -C d*(half (K := K))

theorem axis : z K^2 = base K := by
  rw [base,show (1/4:K) = (1/2)^2 by norm_num,map_pow,z,axisTerm,span]
  linear_combination -X*(half (K := K))

theorem shift : delta (1/2:K) = z K := by
  rw [delta,z,axisTerm]
  linear_combination (half (K := K))

theorem block_eq (v : K) : block (1/2:K) 0 v 0 = B v := by
  change z K*(delta (1/2)^3+C 0*delta (1/2)^2+C v*delta (1/2)+C 0) = _
  rw [shift,map_zero,B,← axis]
  ring

theorem middle_eq (d : K) : middle (1/2:K) d (-d) = M d := by
  rw [middle,M,← axis]
  rw [chord_eq,show (1/2:K)*(1-1/2) = 1/4 by norm_num]
  unfold z
  ring

omit [CharZero K] in
theorem panel_eq (R l : K) : quad.panel₂ R R l = P R l := by
  rw [quad.panel₂,chord,P]
  ring

theorem quad_eq (d R l : K) : quad (1/2:K) d (-d) R R l = G d R l := by
  rw [quad,middle_eq,panel_eq,G,← axis]
  rfl

theorem third_eq (d R l S t : K) :
    third (1/2:K) d (-d) R R l S (-S) (-t/2) t = H d R l S t := by
  rw [third,middle_eq,panel_eq,H,← axis]
  rw [chord_eq,T,show -t/2 = -t*(1/2) by ring,map_mul C (-t),map_neg C t]
  unfold z axisTerm
  ring

end Balanced

end Extra

end J2.DoubleSeven
