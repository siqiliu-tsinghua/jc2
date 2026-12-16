module

public import J2.SevenTen.Ratios
public import J2.GD.Jet.Shifted

/-! # Recovering a polynomial generator from the homogeneous variation equation -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Grid
open Polynomial GD

variable {K : Type*} [Field K] {f g e b d w H G k : K[X]} {J a r c : K} {i j t m n q : ℕ}

/-- Action of the polynomial generator H on a row of external degree r
and vertical exponent d. The factor m clears the divergence denominator. -/
def flow (m r d l : ℕ) (H p : K[X]) : K[X] :=
  (m:K[X])*H*axisY d p - (r:K[X])*axisY l H*p

def det (f g e b : K[X]) := 5*f*b - 7*g*e

theorem theta_flow (H p : K[X]) (m r : ℕ) :
    flow m r (10*r) (10*m) H p = -7*GD.theta m r p H := by
  unfold flow axisY GD.theta
  push_cast
  ring

theorem identity (h : GD.theta 7 5 f g = C J*X^17) (hi : m+i = 12)
    (hl : term 0 i f b + term i 0 e g = 0) :
    flow m 5 50 (120+109*i) (det f g e b) f = (m:K[X])*7*(C J*X^17)*e := by
  have he : (m:K[X]) = 12-i := by
    apply eq_sub_of_add_eq
    simpa using congrArg (Nat.cast : ℕ → K[X]) hi
  rw [← h]
  unfold flow det axisY
  unfold term axisY at hl
  simp only [GD.theta,GD.radial,map_sub,derivative_mul,derivative_ofNat] at *
  push_cast at *
  rw [he]
  linear_combination -5*f*hl

theorem flow_shift (m i : ℕ) (hi : m+i = 12) (p H : K[X]) :
    flow m 5 50 (120+109*i) H p = -7*shifted m 5 (17*i) p H := by
  have he : (m:K[X]) = 12-i := by
    apply eq_sub_of_add_eq
    simpa using congrArg (Nat.cast : ℕ → K[X]) hi
  unfold flow axisY shifted GD.theta
  push_cast
  rw [he]
  ring

theorem axis_mul (d l : ℕ) (p q : K[X]) :
    axisY (d+l) (p*q) = axisY d p*q+p*axisY l q := by
  simp only [axisY,GD.radial,derivative_mul,Nat.cast_add]
  ring

theorem shift_flow (m t : ℕ) (a : K) (p H : K[X]) :
    flow m 5 50 (120+109*(t+1)) ((C a*X^17)*H) p =
      (C a*X^17)*flow m 5 50 (110+109*t) H p := by
  unfold flow
  rw [show 120+109*(t+1) = 119+(110+109*t) by omega,axis_mul,
    show axisY 119 (C a*X^17) = 0 by
      rw [axisY,GD.radial,derivative_C_mul,derivative_X_pow,map_natCast]
      norm_num
      ring]
  ring

theorem determinant (m t : ℕ) (H f g : K[X]) :
    det f g (flow m 5 50 (110+109*t) H f) (flow m 7 70 (110+109*t) H g) =
      C ((m:K)*7)*GD.theta 7 5 f g*H := by
  unfold det flow axisY GD.theta
  simp only [map_mul,map_ofNat,map_natCast]
  push_cast
  ring

variable [CharZero K]

theorem recover (h : GD.theta 7 5 f g = C J*X^17) (hj : J ≠ 0) (hf : f.coeff 0 = 1)
    (hi : m+(t+1) = 12) (hm : 0 < m)
    (hl : term 0 (t+1) f b + term (t+1) 0 e g = 0)
    (hd : (det f g e b).natDegree ≤ 17+n) :
    ∃ H, H.natDegree ≤ n ∧ e = flow m 5 50 (110+109*t) H f ∧
      b = flow m 7 70 (110+109*t) H g := by
  have he := identity h hi hl
  have hx : X^17 ∣ det f g e b := by
    rw [flow_shift _ _ hi] at he
    apply shifted_unique (m := m) (n := 5) (h := 17*(t+1)) (by decide) (hf.trans_ne one_ne_zero)
    · apply (xpow_cancel (f := (-7:K[X])) (by norm_num)).mp
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
    intro ht
    omega
  let l : K := m*7*J
  have hn : l ≠ 0 := mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (by norm_num)) hj
  have hs : C l*X^17 ∣ det f g e b :=
    by
      obtain ⟨T,hT⟩ := hx
      refine ⟨C l⁻¹*T,?_⟩
      rw [hT,mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]
  obtain ⟨H,hH⟩ := hs
  have hz := mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero 17 (X_ne_zero (R := K)))
  have hu : (m:K[X])*7*(C J*X^17) = C l*X^17 := by
    simp only [l,map_mul,map_natCast,map_ofNat]
    ring
  rw [hH,shift_flow,hu] at he
  have he' := (mul_left_cancel₀ hz he).symm
  refine ⟨H,?_,he',?_⟩
  · by_cases hh : H = 0
    · simp [hh]
    rw [hH,natDegree_mul hz hh,natDegree_C_mul hn,natDegree_X_pow] at hd
    omega
  have ht := determinant m t H f g
  rw [← he',h,show C ((m:K)*7)*(C J*X^17) = C l*X^17 by
    rw [← hu,map_mul,map_natCast,map_ofNat],← hH] at ht
  have hf' : f ≠ 0 := fun hh => one_ne_zero (α := K) (by rw [← hf,hh,coeff_zero])
  exact (mul_left_cancel₀ (mul_ne_zero (by norm_num : (5:K[X]) ≠ 0) hf')
    (sub_left_inj.mp ht)).symm

end J2.SevenTen.Grid
