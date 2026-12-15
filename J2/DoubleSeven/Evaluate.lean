module

public import J2.DoubleSeven.Balanced

/-! # Reading the one additional moment as a coefficient in the quadratic span -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {d l q t v R S : K}
open TwoTwentyEight

namespace Extra

namespace Balanced

def atSpan (k : ℕ) (f : K[X]) := rho k (z K*f)

variable (k : ℕ) (a : K) (f g p : K[X])

theorem start : rho k (z K*f) = atSpan k (f*1) := by rw [mul_one,atSpan]
theorem plus : atSpan k ((f+g)*p) = atSpan k (f*p)+atSpan k (g*p) := by
  simp only [atSpan,add_mul,mul_add,map_add]
theorem scale : atSpan k (C a*f) = a*atSpan k f := by
  rw [atSpan,mul_left_comm,rho_C,atSpan]
theorem number : atSpan k (3*f) = 3*atSpan k f := by
  rw [← map_ofNat (C : K →+* K[X]) 3,scale]
theorem zero : atSpan 0 f = 0 := by rw [atSpan,rho_zero]
theorem step : atSpan (k+1) (span K*f) = atSpan k f := by
  rw [atSpan,mul_left_comm,add_comm]
  simpa only [pow_one,atSpan] using rho_shift (z K*f) 1 k
theorem finish : atSpan k (1:K[X]) = (mass k 1 : K)-(1/2)*(mass k 0:K) := by
  rw [atSpan,mul_one,z,axisTerm,map_sub,← rho_power (K := K),← rho_power (K := K),
    pow_one,pow_zero,← rho_C,mul_one]

def expr (d v R l S t : K) :=
  -192*R*d-128*R*v-56*R-64*S-512*d^3*v-448*d^3-256*d^2*v^2-448*d^2*v-
  96*d^2-384*d*l*v-288*d*l-80*d*v^2-40*d*v-5*d-64*l*v^2-80*l*v-10*l+64*t*v+48*t

set_option maxHeartbeats 2200000 in
theorem read [CharZero K] (d v R l S t : K) :
    32*observe (z K) (B v) (M d) (G d R l) (H d R l S t) = expr d v R l S t := by
  simp only [observe,mul_assoc]
  rw [start,start,start,start]
  simp only [H,G,M,B,base,P,T,show ∀ x : K[X], x^3 = x*(x*x) from fun x => by ring,sq,
    mul_assoc,plus,step,scale,number,zero,finish]
  norm_num [mass,Nat.choose,expr]
  ring

end Balanced

end Extra

end J2.DoubleSeven
