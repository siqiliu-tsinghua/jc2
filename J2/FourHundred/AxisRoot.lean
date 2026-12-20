module

public import J2.FourHundred.AxisReflect

/-! # Lifting the simple root of the implicit cubic equation -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial GD

variable {K : Type*} [Field K] {s : Law K} {p q w v f g r t u : K[X]}
    {m n i j k : ℕ} {a b c d e : K}

theorem inv_mod (hw : w.eval 0 = 1) (m : ℕ) :
    ∃ v, v.eval 0 = 1 ∧ Agree (m+1) (w*v) 1 := by
  have hc : IsCoprime X w := by
    simpa using Residue.coprime_linear (z := 0) (v := w) (hw.trans_ne one_ne_zero)
  obtain ⟨A,B,h⟩ := hc.pow_left (m := m+1)
  have hv := congrArg (eval 0) h
  refine ⟨B,by simpa [hw] using hv,-A,?_⟩
  linear_combination h

namespace Law

def diff (s : Law K) (t p q r : K[X]) :=
  q^2+q*r+r^2-C s.a*t*p^3-C s.b*t^2*p*(q+r)-C s.d*t^4*p^2-
    C s.e*t^5*(q+r)-C s.g*t^7*p

theorem diff_mul (s : Law K) (t p q r : K[X]) :
    s.form t p q-s.form t p r = s.diff t p q r*(q-r) := by
  unfold form diff
  ring

theorem diff_zero (s : Law K) (p : K[X]) (ht : t.eval 0 = 0)
    (hq : q.eval 0 = 1) (hr : r.eval 0 = 1) : (s.diff t p q r).eval 0 = 3 := by
  norm_num [diff,ht,hq,hr]

theorem transform (s : Law K) (w t r : K[X]) :
    s.form (w*t) (w^3) (w^5*r) = w^15*s.form t 1 r := by
  unfold form
  ring

theorem congr (s : Law K) (q : K[X]) (ht : Agree n t u) (hp : Agree n p r) :
    Agree n (s.form t p q) (s.form u r q) := by
  unfold form
  repeat' first
    | exact ht
    | exact hp
    | apply Agree.refl
    | apply Agree.sub
    | apply Agree.pow
    | apply Agree.mul

variable [CharZero K]

theorem unique (h : X^n ∣ s.form t p q) (hh : X^n ∣ s.form t p r)
    (ht : t.eval 0 = 0) (hq : q.eval 0 = 1) (hr : r.eval 0 = 1) : Agree n q r := by
  have he := dvd_sub h hh
  rw [diff_mul,xpow_cancel (by rw [diff_zero _ _ ht hq hr]; norm_num)] at he
  exact he

theorem lift (s : Law K) (n : ℕ) :
    ∃ H : K[X], H.eval 0 = 1 ∧ X^(n+1) ∣ s.form X 1 H := by
  induction n with
  | zero =>
    refine ⟨1,by simp,?_⟩
    rw [zero_add,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero]
    simp [form]
  | succ n ih =>
    obtain ⟨H,hh,hd⟩ := ih
    let F := s.form X 1 H
    have hf : F.eval 0 = 0 := by simp [F,form,hh]
    let L := H-C (3:K)⁻¹*F
    have hl : L.eval 0 = 1 := by simp [L,hf,hh]
    refine ⟨L,hl,?_⟩
    have hx : X ∣ 1-C (3:K)⁻¹*s.diff X 1 H L := by
      rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_one,eval_mul,eval_C,
        s.diff_zero _ (by simp) hh hl]
      norm_num
    rw [pow_succ,show s.form X 1 L = F*(1-C (3:K)⁻¹*s.diff X 1 H L) by
      have he := s.diff_mul X 1 H L
      rw [show H-L = C (3:K)⁻¹*F by unfold L; ring] at he
      change F-s.form X 1 L = _ at he
      linear_combination -he]
    exact mul_dvd_mul hd hx

end Law

end J2.FourHundred.Axis
