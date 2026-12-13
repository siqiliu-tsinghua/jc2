module

public import J2.FourFive.Angle

/-! # Weighted system over the normalized angular parameter -/

@[expose] public section
noncomputable section
namespace J2.FourFive
open Polynomial

variable {K : Type*} [Field K] {F : Form K} {G : Polynomial K} {j : K}

structure Reduced (p q r : Polynomial K) (f g h : K) : Prop where
  pd : p.natDegree ≤ 2
  qd : q.natDegree ≤ 3
  rd : r.natDegree ≤ 4
  zero : r.coeff 0 = 0
  nontrivial : q.coeff 0 = 0 → r.coeff 1 = 0 → False
  point : 1+p.coeff 2+q.coeff 3+r.coeff 4 = 0
  angle : -8+5*p.coeff 2^2+10*p.coeff 2*q.coeff 3 = 0
  first : ∀ i : ℕ, 1 ≤ i → i ≤ 6 → (firstIntegral p q r (C f) (C g) (C h)).coeff i = 0
  second : ∀ i : ℕ, 1 ≤ i → i ≤ 6 → (secondIntegral p q r (C f) (C g) (C h)).coeff i = 0

variable [CharZero K]

theorem Rows.nontrivial (w : Rows F G j) (hj : j ≠ 0)
    (hq : F.q.coeff 0 = 0) (hr : F.r.coeff 1 = 0) : False := by
  obtain ⟨hs,hl,hm⟩ := w.vanishing hj
  have he := w.o0
  rw [hs,hl,w.translate hj] at he
  have hr' : (derivative F.r).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative,hr,zero_mul]
  rw [coeff_zero_eq_eval_zero] at hq
  have hh := congrArg (eval 0) he
  simp [hq,hr',hj,F.un] at hh

theorem low_coeff {p : Polynomial K} {j : K}
    (h : derivative p = C j*X^6) (i : ℕ) (hi : 1 ≤ i) (ht : i ≤ 6) : p.coeff i = 0 := by
  cases i with
  | zero => omega
  | succ i =>
    have hh := congrArg (fun f => f.coeff i) h
    rw [coeff_derivative,coeff_C_mul_X_pow,ite_eq_right (by omega)] at hh
    exact (mul_eq_zero.mp hh).resolve_right (by exact_mod_cast Nat.succ_ne_zero i)

theorem System.reduce (w : System F G j) :
    ∃ p q r : Polynomial K, ∃ f g h : K, Reduced p q r f g h := by
  have t := w.rows
  obtain ⟨hp,hq⟩ := w.original (t.translate w.jn)
  let l := (F.u.coeff 7)⁻¹
  have hn : l ≠ 0 := inv_ne_zero (t.uTop hp hq w.jn)
  have he : l*F.u.coeff 7 = 1 := inv_mul_cancel₀ (t.uTop hp hq w.jn)
  let z := F.r.coeff 0
  let p := C (l^2)*F.p
  let q := C (l^3)*F.q
  let r := C (l^4)*(F.r-C z)
  let f := l^2*F.f.coeff 0
  let g := l^3*F.g.coeff 0
  let h := l^4*(F.h.coeff 0+40*z)
  have hf : C f = C l^2*F.f := by
    rw [show f = _ from rfl,map_mul,map_pow,← eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp t.df)]
  have hg : C g = C l^3*F.g := by
    rw [show g = _ from rfl,map_mul,map_pow,← eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp t.dg)]
  have hh : C h = C l^4*(F.h+40*C z) := by
    unfold h
    rw [map_mul,map_pow,map_add,map_mul,map_ofNat (C : K →+* Polynomial K) 40,← eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp t.dh)]
  refine ⟨p,q,r,f,g,h,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show p = _ from rfl,natDegree_C_mul (pow_ne_zero _ hn)];exact F.pd
  · rw [show q = _ from rfl,natDegree_C_mul (pow_ne_zero _ hn)];exact F.qd
  · rw [show r = _ from rfl,natDegree_C_mul (pow_ne_zero _ hn)]
    exact (natDegree_sub_le _ _).trans (max_le F.rd (by simp))
  · simp [r,z]
  · intro h₁ h₂
    apply t.nontrivial w.jn
    · rw [show q = _ from rfl,coeff_C_mul] at h₁
      exact (mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ hn)
    · rw [show r = _ from rfl,coeff_C_mul,coeff_sub,coeff_C,ite_eq_right (by decide),sub_zero] at h₂
      exact (mul_eq_zero.mp h₂).resolve_left (pow_ne_zero _ hn)
  · simp only [p,q,r,coeff_C_mul,coeff_sub,coeff_C,ite_eq_right (by decide : ¬4 = (0:ℕ)),sub_zero]
    have ht := congrArg (fun a => l^4*a) (topP hp)
    change l^4*(_+_+_+_) = _ at ht
    rw [mul_add,mul_add,mul_add,← mul_pow,he,one_pow,
      show l^4*(F.p.coeff 2*F.u.coeff 7^2) = l^2*F.p.coeff 2 by
        rw [show l^4*(F.p.coeff 2*F.u.coeff 7^2) = l^2*F.p.coeff 2*(l*F.u.coeff 7)^2 by ring,he];ring,
      show l^4*(F.q.coeff 3*F.u.coeff 7) = l^3*F.q.coeff 3 by
        rw [show l^4*(F.q.coeff 3*F.u.coeff 7) = l^3*F.q.coeff 3*(l*F.u.coeff 7) by ring,he];ring] at ht
    simpa using ht
  · simp only [p,q,coeff_C_mul]
    linear_combination l^5*t.angle hp hq+
      (8*((l*F.u.coeff 7)^4+(l*F.u.coeff 7)^3+(l*F.u.coeff 7)^2+l*F.u.coeff 7+1)-
        5*l^4*F.p.coeff 2^2)*he
  · have h₁ : firstIntegral p q r (C f) (C g) (C h) =
        C l^6*(firstIntegral F.p F.q F.r F.f F.g F.h + 24*F.f*C z) := by
      rw [hf,hg,hh]
      simp only [p,q,r,firstIntegral,map_pow]
      ring
    intro i hi _
    rw [h₁]
    apply coeff_eq_zero_of_natDegree_lt
    rw [derivative_eq_zero.mp (by
      simp only [derivative_mul,derivative_add,derivative_pow,derivative_C,
        derivative_ofNat,t.first,t.df];ring)]
    omega
  · have h₂ : secondIntegral p q r (C f) (C g) (C h) =
        C l^7*(secondIntegral F.p F.q F.r F.f F.g F.h + 16*F.g*C z) := by
      rw [hf,hg,hh]
      simp only [p,q,r,secondIntegral,map_pow]
      ring
    rw [h₂]
    apply low_coeff (j := l^7*16*j)
    simp only [derivative_mul,derivative_add,derivative_pow,derivative_C,derivative_ofNat,
      t.second,t.dg,(t.vanishing w.jn).1,map_zero,map_mul,map_ofNat,map_pow]
    ring

end J2.FourFive
