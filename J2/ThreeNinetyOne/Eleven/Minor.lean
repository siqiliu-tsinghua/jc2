module

public import J2.ThreeNinetyOne.Eleven.Compact

/-! # Two determinantal conditions in degrees thirty-nine through forty-one -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}


/-- After subtracting the multiple of the homogeneous solution, the first
two coefficients of the quotient are given by T/h. The higher ones only
involve the part of h^6 Dh beyond the degree bound on s. -/
def column (h T : K[X]) (i : ℕ) :=
  h.coeff (i+2)*T.coeff 0 + h.coeff (i+1)*(T.coeff 1-h.coeff 1*T.coeff 0)-T.coeff (i+2)

def columnHigh (h : K[X]) (i : ℕ) :=
  ∑ j ∈ Finset.range (i+1), h.coeff j*(h^6*GD.radial h).coeff (39+(i-j))

def minor (h T : K[X]) (i : ℕ) :=
  column h T 0*columnHigh h i-column h T i*columnHigh h 0

variable [CharP K 7]

theorem Response.long_low (hr : Response 7 37 38 h r s T J) (h₀ : h.coeff 0 = 1) :
    Agree 42 r (C (r.coeff 0)*h^7) := by
  obtain ⟨t,ht,dt⟩ := prefix_six h
  have he := pow_dvd_pow_of_dvd ht.symm 7
  rw [sub_pow_char _ _ (p:=7),← pow_mul] at he
  apply (show Agree 42 r (C (r.coeff 0)*t^7) by
    exact Agree.of_coeff (fun _ _ => congrArg (fun p : K[X] => p.coeff _) (hr.prefix h₀ ht dt))).trans
  exact (Agree.refl _).mul (show Agree 42 (t^7) (h^7) from he)

theorem Response.quotient (hr : Response 7 37 38 h r s T J) (h₀ : h.coeff 0 = 1) :
    ∃ w : K[X], s-C (r.coeff 0)*(h^6*GD.radial h) = X^37*w ∧
      Agree 5 (h*w) (C J*T) := by
  have ha : Agree 42 (h*(s-C (r.coeff 0)*(h^6*GD.radial h))) (C J*X^37*T) := by
    apply Agree.trans _ (hr.equation.lower (by decide : 42 ≤ 49))
    rw [show h*(s-C (r.coeff 0)*(h^6*GD.radial h)) =
      h*s-GD.radial h*(C (r.coeff 0)*h^7) by ring]
    exact (Agree.refl _).sub ((Agree.refl _).mul (hr.long_low h₀).symm)
  have hn : h.eval 0 ≠ 0 := by rw [← coeff_zero_eq_eval_zero,h₀]; exact one_ne_zero
  obtain ⟨w,hw⟩ := (xpow_cancel hn).mp
    ((ha.lower (by decide : 37 ≤ 42)).dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  refine ⟨w,hw,?_⟩
  rw [Agree,hw,show h*(X^37*w)-C J*X^37*T = X^37*(h*w-C J*T) by ring,
    show 42 = 37+5 from rfl,pow_add] at ha
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero (R:=K)))).mp ha

theorem Response.columns (hr : Response 7 37 38 h r s T J) (h₀ : h.coeff 0 = 1)
    (hi : i ≤ 2) : J*column h T i = r.coeff 0*columnHigh h i := by
  obtain ⟨w,hw,hq⟩ := hr.quotient h₀
  have hw₀ := hq.coeff (by decide : 0 < 5)
  rw [mul_coeff_zero,h₀,one_mul,coeff_C_mul] at hw₀
  have hw₁ := hq.coeff (by decide : 1 < 5)
  rw [mul_coeff_one,h₀,one_mul,coeff_C_mul,hw₀] at hw₁
  have hw₂ : ∑ j ∈ Finset.range (i+1), h.coeff j*w.coeff (i+2-j) =
      -(r.coeff 0*columnHigh h i) := by
    rw [columnHigh,Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    have he := congrArg (fun p : K[X] => p.coeff (37+(i+2-j))) hw
    have hs : s.coeff (37+(i+2-j)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (hr.ds.trans_lt (by omega))
    rw [coeff_sub,hs,coeff_C_mul,add_comm 37 (i+2-j),coeff_X_pow_mul,
      show i+2-j+37 = 39+(i-j) by omega] at he
    rw [← he]
    ring
  have hh := hq.coeff (show i+2 < 5 by omega)
  rw [coeff_C_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j l => h.coeff j*w.coeff l),Finset.sum_range_succ,Finset.sum_range_succ,
    hw₂,Nat.sub_self,show i+2-(i+1) = 1 by omega,hw₀] at hh
  unfold column
  linear_combination hh - h.coeff (i+1)*hw₁

theorem Response.minor_zero (hr : Response 7 37 38 h r s T J) (h₀ : h.coeff 0 = 1)
    (hj : J ≠ 0) (hi : i ≤ 2) : minor h T i = 0 := by
  apply mul_left_cancel₀ hj
  unfold minor
  linear_combination columnHigh h i*hr.columns h₀ (by decide : 0 ≤ 2) -
    columnHigh h 0*hr.columns h₀ hi

end J2.ThreeNinetyOne.Eleven
