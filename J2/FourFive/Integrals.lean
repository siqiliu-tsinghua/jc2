module

public import J2.FourFive.Calculate

/-! # First integrals of the odd rows of the Jacobian

The constants f, g, h and k have been multiplied by 4, 4, 32 and 16
respectively. This keeps every identity integral.
-/

@[expose] public section
noncomputable section
namespace J2.FourFive
open Polynomial

variable {K : Type*} [Field K] {F : Form K} {G : Polynomial K} {j : K}

namespace Form

def f (F : Form K) := 4*F.b-5*F.p
def g (F : Form K) := 4*F.c-4*F.a*F.p-5*F.q
def h (F : Form K) := 32*F.d-32*F.a*F.q-40*F.r-5*F.p^2-6*F.f*F.p
def k (F : Form K) := 16*F.e-16*F.a*F.r-5*F.p*F.q-3*F.f*F.q-2*F.g*F.p

end Form

def firstIntegral (p q r f g h : Polynomial K) :=
  3*f*p^2-h*p+5*p^3-40*p*r-16*g*q-20*q^2-24*f*r

def secondIntegral (p q r f g h : Polynomial K) :=
  6*f*p*q+4*g*p^2+15*p^2*q-h*q-40*q*r-16*g*r

namespace Rows
variable [CharZero K] (w : Rows F G j)
include w

theorem da : derivative F.a = 0 := (mul_eq_zero.mp w.o7).resolve_left (by norm_num)

theorem df : derivative F.f = 0 := by
  simp only [Form.f,derivative_sub,derivative_mul,derivative_ofNat]
  apply mul_left_cancel₀ (by norm_num : (2:Polynomial K) ≠ 0)
  linear_combination w.o6

theorem dc : 4*derivative F.c-4*F.a*derivative F.p-5*derivative F.q = 0 := by
  have h := w.o5
  rw [w.da] at h
  apply mul_left_cancel₀ (by norm_num : (2:Polynomial K) ≠ 0)
  linear_combination h

theorem dg : derivative F.g = 0 := by
  simp only [Form.g,derivative_sub,derivative_mul,derivative_ofNat,w.da]
  linear_combination w.dc

theorem dd : 32*derivative F.d-32*F.a*derivative F.q-40*derivative F.r-
    10*F.p*derivative F.p-6*F.f*derivative F.p = 0 := by
  have h := w.o4
  rw [w.da] at h
  unfold Form.f
  linear_combination 4*h-2*F.p*w.o6

theorem dh : derivative F.h = 0 := by
  simp only [Form.h,derivative_sub,derivative_mul,derivative_ofNat,w.da,w.df,derivative_pow,C_eq_natCast]
  linear_combination w.dd

theorem de : 16*derivative F.e-16*F.a*derivative F.r-
    5*(derivative F.p*F.q+F.p*derivative F.q)-3*F.f*derivative F.q-
    2*F.g*derivative F.p = 0 := by
  unfold Form.f Form.g
  apply mul_left_cancel₀ (by norm_num : (2:Polynomial K) ≠ 0)
  linear_combination 4*w.o3-F.q*w.o6-4*F.p*w.dc

theorem dk : derivative F.k = 0 := by
  simp only [Form.k,derivative_sub,derivative_mul,derivative_ofNat,w.da,w.df,w.dg]
  linear_combination w.de

theorem first : derivative (firstIntegral F.p F.q F.r F.f F.g F.h) = 0 := by
  simp only [firstIntegral,derivative_sub,derivative_add,derivative_mul,derivative_ofNat,
    w.df,w.dg,w.dh,derivative_pow,C_eq_natCast]
  have hd := w.dd
  unfold Form.h Form.g Form.f
  unfold Form.f at hd
  linear_combination 16*w.o2-8*F.q*w.dc-2*F.p*hd

theorem second : derivative (secondIntegral F.p F.q F.r F.f F.g F.h) =
    16*C j*X^6 + 96*C F.l*C F.s*X^5 := by
  simp only [secondIntegral,derivative_sub,derivative_add,derivative_mul,derivative_ofNat,
    w.df,w.dg,w.dh,derivative_pow,C_eq_natCast]
  have hd := w.dd
  have he := w.de
  unfold Form.h Form.g Form.f
  unfold Form.g Form.f at he
  unfold Form.f at hd
  linear_combination 16*w.o1-F.q*hd-4*F.p*he

end Rows
end J2.FourFive
