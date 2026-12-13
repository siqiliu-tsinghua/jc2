module

public import J2.ThreeFives.Second

/-! # The quadratic variance and the free polynomial of degree twelve -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial

variable {K : Type*} [Field K] {r s e i j k m n : ℕ} {J a b c L d h u v : K}
    {f g F G H I A B T W U V Z : Polynomial K}
local notation "D" => GD.radial

def curvature (e : ℕ) (f : Polynomial K) :=
  (e:Polynomial K)*f*D (D f) - ((e:Polynomial K)-1)*(D f)^2

def partA (e : ℕ) (f : Polynomial K) :=
  20*(e:Polynomial K)^2*f^2 - 18*(e:Polynomial K)*f*D f + 4*curvature e f

def partB (e : ℕ) (f : Polynomial K) :=
  6*(e:Polynomial K)^2*f^2 - 5*(e:Polynomial K)*f*D f + curvature e f

def correction (e : ℕ) (a b : K) (f : Polynomial K) := C a*partA e f+C b*partB e f

set_option maxHeartbeats 1500000 in
theorem variance_formula (e : ℕ) (v d : K) (f H : Polynomial K) :
    (e:Polynomial K)*f*secondRow e d f (flow e 0 v f) H-
      ((e:Polynomial K)-1)*firstRow e d f (flow e 0 v f)^2 =
    (e:Polynomial K)*f*residual e v (flow e 0 v f) H+
      X^2*correction e (v^2-v*d) (d^2) f := by
  simp only [firstRow,secondRow,grad,flow,residual,partA,partB,curvature,correction,
    GD.radial,derivative_mul,derivative_natCast,derivative_C,derivative_X,
    map_pow,map_mul,map_ofNat,map_add,map_sub,map_zero,Nat.cast_zero,
    Nat.cast_one,derivative_ofNat]
  ring

open TwoTwenty (wedge operator operator_low wedge_degree extract shift_operator)

theorem correction_nonzero [CharZero K] (hl : L ≠ 0) (hv : 5*v = L+3*d) :
    v^2-v*d ≠ 0 ∨ d^2 ≠ 0 := by
  by_contra! h
  obtain ⟨hv',hd⟩ := h
  have hd' : d = 0 := by simpa using hd
  have hv'' : v = 0 := by simpa [hd'] using hv'
  simp [hv'',hd',hl.symm] at hv

theorem flow_residual (h : Layers r s J u L b d f g (flow r 0 v f) (flow s 0 v g) H I) :
    X^6 ∣ (r:Polynomial K)*f*residual r v (flow r 0 v f) H+
      X^2*correction r (v^2-v*d) (d^2) f := by
  rw [← variance_formula]
  exact h.axis.variance

theorem solution [CharZero K] (p : Pure r s J f g)
    (h : linear r s 2 f g H I = 2*(C u*X*(C J*X^17)))
    (hh : 2*H.natDegree ≤ 5*r+2) (hi : 2*I.natDegree ≤ 5*s+2) :
    ∃ Z : Polynomial K, Z.natDegree ≤ 12 ∧
      5*X^11*H = (r:Polynomial K)*f*(2*C u*X^12)+GD.theta r 5 Z f := by
  have hc := cramer_first (k := 2) (m := 5) (r := r) (s := s) p.total f g H I
  rw [p.equation,h,show 3*2 = 6 by rfl] at hc
  have hd : (wedge r s f g H I).natDegree ≤ 6+12 := by
    have := p.total
    have := p.df
    have := p.dg
    apply wedge_degree <;> omega
  have hv : X^6 ∣ wedge r s f g H I := by
    apply operator_low (r := r) (m := 5) (n := 6) (by have := p.left; omega) p.f0 _
      (fun hn => (lt_irrefl _ hn).elim)
    rw [show operator r 5 6 f (wedge r s f g H I) =
        (5:Polynomial K)*(C J*X^17)*H-(r:Polynomial K)*f*(2*(C u*X*(C J*X^17))) by
      push_cast at hc
      linear_combination -hc]
    have hx : X^6 ∣ C J*X^17 := dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hx _) _) _)
  obtain ⟨Z,hZ,hw⟩ := extract p.jn hd hv
  rw [hw,shift_operator] at hc
  push_cast at hc
  refine ⟨Z,hZ,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr p.jn) (pow_ne_zero 6 (X_ne_zero (R := K))))
  rw [GD.theta]
  push_cast
  linear_combination hc

end J2.ThreeFives
