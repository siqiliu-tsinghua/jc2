module

public import J2.Octic.Positive

/-! # Five negative coefficients from the low Jacobian rows -/

@[expose] public section
noncomputable section
namespace J2.Octic
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {J : K}
  {h a b c d e m : Polynomial K}

variable {g9 g8 g7 g6 g5 g4 g3 g2 g1 g0 : K}

def L (a : Polynomial K) (g6 : K) := 80*a+12*C g6
def M (b : Polynomial K) (g4 : K) := 80*b+8*C g4
def N (a c : Polynomial K) (g6 g2 : K) := 80*c-480*a^2-48*a*C g6+4*C g2

def F (a b d e : Polynomial K) (g6 g4 : K) := L a g6*e+M b g4*d
def G (a b c d e : Polynomial K) (g6 g4 g2 : K) := M b g4*e+N a c g6 g2*d
def T (h a b c d e : Polynomial K) (g6 g4 g2 : K) :=
  L a g6*c+40*b^2+8*b*C g4-160*h*d^2+80*d*e-160*a^3-24*a^2*C g6+4*a*C g2

def first (h a b c d e : Polynomial K) (g9 g7 g6 g5 g4 g3 g1 : K) :=
  C g9*(252*h^5+(36*a^2*h+36*a*b+360*a*h^3+108*b*h^2+36*c*h+18*d^2)) +
  (C g7*(70*h^4+(-14*a^2+84*a*h^2+28*b*h+14*c)) +
  (C g5*(20*h^3+(20*a*h+10*b)) +
  (C g3*(6*h^2+6*a)+(F a b d e g6 g4+2*C g1*h))))

def third (h a b c d e : Polynomial K) (g6 g4 g2 g1 : K) :=
  G a b c d e g6 g4 g2 - 2*h*F a b d e g6 g4 + (2*a+2*h^2)*C g1

def fourth (h a b c d e : Polynomial K) (g6 g4 g2 : K) :=
  M b g4*c+40*e^2-480*a^2*b-32*a^2*C g4-48*a*b*C g6+4*b*C g2-
    480*a*d^2-24*d^2*C g6-320*d*e*h

def fifth (a b c d e : Polynomial K) (g6 g4 g2 : K) :=
  -480*a^2*e-960*a*b*d-64*a*d*C g4-48*a*e*C g6-48*b*d*C g6+
    80*c*e-160*d^3+4*e*C g2

set_option maxHeartbeats 3500000 in
theorem identity1 (f : Positive Q h a b c d e g9 g8 g7 g6 g5 g4 g3 g2 g1 g0) :
    slice (jac (form h a b c d e) Q) 6 =
      8*derivative (first h a b c d e g9 g7 g6 g5 g4 g3 g1) := by
  rw [bracket]
  norm_num [Finset.sum_range_succ,p,f.q7,f.q6,f.q5,f.q4,f.q3,f.q2,f.q1,f.q0,
    first,F,L,M,derivative_mul,derivative_pow,map_ofNat]
  ring

set_option maxHeartbeats 3500000 in
theorem identity2 (f : Positive Q h a b c d e 0 g8 0 g6 0 g4 0 g2 0 g0) :
    slice (jac (form h a b c d e) Q) 5 =
      8*derivative (T h a b c d e g6 g4 g2) := by
  rw [bracket]
  norm_num [Finset.sum_range_succ,p,f.q6,f.q5,f.q4,f.q3,f.q2,f.q1,f.q0,
    T,L,derivative_mul,derivative_pow,map_ofNat]
  ring

set_option maxHeartbeats 3500000 in
theorem identity3 (f : Positive Q h a b c d e 0 g8 0 g6 0 g4 0 g2 g1 g0) :
    slice (jac (form h a b c d e) Q) 4 =
      8*derivative (third h a b c d e g6 g4 g2 g1) +
      80*h*derivative (F a b d e g6 g4+2*C g1*h) := by
  rw [bracket]
  norm_num [Finset.sum_range_succ,p,f.q5,f.q4,f.q3,f.q2,f.q1,f.q0,
    third,G,F,L,M,N,derivative_mul,derivative_pow,map_ofNat]
  ring

set_option maxHeartbeats 3500000 in
theorem identity4 (f : Positive Q h a b c d e 0 g8 0 g6 0 g4 0 g2 0 g0) :
    slice (jac (form h a b c d e) Q) 3 =
      8*derivative (fourth h a b c d e g6 g4 g2) +
      64*h*derivative (T h a b c d e g6 g4 g2) := by
  rw [bracket]
  norm_num [Finset.sum_range_succ,p,f.q4,f.q3,f.q2,f.q1,f.q0,
    fourth,T,L,M,derivative_mul,derivative_pow,map_ofNat]
  ring

set_option maxHeartbeats 3500000 in
theorem identity5 (f : Positive Q h a b c d e 0 g8 0 g6 0 g4 0 g2 0 g0) :
    slice (jac (form h a b c d e) Q) 2 =
      8*derivative (fifth a b c d e g6 g4 g2) -
      16*derivative h*G a b c d e g6 g4 g2 + 32*h*derivative (G a b c d e g6 g4 g2) +
      (16*derivative a - 128*h*derivative h)*F a b d e g6 g4 +
      (128*h^2+64*a)*derivative (F a b d e g6 g4) := by
  rw [bracket]
  norm_num [Finset.sum_range_succ,p,f.q3,f.q2,f.q1,f.q0,
    fifth,F,G,L,M,N,derivative_mul,derivative_pow,map_ofNat]
  ring

end J2.Octic
