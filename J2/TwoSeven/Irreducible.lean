module

public import J2.TwoSeven.Quintic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # The integral polynomial of 13 times the corner parameter

Reduction modulo 67 detects both possible proper factor degrees.
For a monic quadratic X²-aX-b we test the two remainder coefficients.
-/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open Polynomial

def integralPoly : ℤ[X] :=
  X^5-C 388*X^4+C 3472*X^3-C 514800*X^2+C 10123776*X-C 242970624

section
variable {R : Type*} [CommRing R]

def r1 (a : R) := a^5-388*a^4+3472*a^3-514800*a^2+10123776*a-242970624

def r2 (a b : R) : R × R :=
  let c := a-388
  let d := 3472+b+a*c
  let e := -514800+b*c+a*d
  (10123776+b*d+a*e, -242970624+b*e)

end

theorem no_root : ∀ a : ZMod 67, r1 a ≠ 0 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem no_quadratic : ∀ a b : ZMod 67, r2 a b ≠ (0,0) := by decide +kernel

theorem integral_degree : integralPoly.Monic ∧ integralPoly.natDegree = 5 := by
  have hh : integralPoly.natDegree ≤ 5 := by
    unfold integralPoly
    compute_degree!
  have hc : integralPoly.coeff 5 = 1 := by
    simp [integralPoly,coeff_X_pow,coeff_X]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 5 hh hc,
    natDegree_eq_of_le_of_coeff_ne_zero hh (hc ▸ one_ne_zero)⟩

theorem no_linear_dvd (a : ℤ) : ¬ (X-C a) ∣ integralPoly := by
  intro hd
  have he := eval_eq_zero_of_dvd_of_eval_eq_zero hd (x := a) (by simp)
  have hr : r1 a = 0 := by simpa [integralPoly,r1] using he
  apply no_root (a : ZMod 67)
  have hh := congrArg (Int.castRingHom (ZMod 67)) hr
  simpa only [r1,map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] using! hh

theorem remainder (a b : ℤ) :
    (X^2-C a*X-C b) ∣ integralPoly-(C (r2 a b).1*X+C (r2 a b).2) := by
  let c := a-388
  let d := 3472+b+a*c
  let e := -514800+b*c+a*d
  refine ⟨X^3+C c*X^2+C d*X+C e,?_⟩
  simp only [integralPoly,r2,e,d,c,map_sub,map_add,map_mul,map_neg,map_ofNat]
  ring

theorem no_quadratic_dvd {q : ℤ[X]} (hm : q.Monic) (hd : q.natDegree = 2)
    (h : q ∣ integralPoly) : False := by
  let a := -q.coeff 1
  let b := -q.coeff 0
  have he : q = X^2-C a*X-C b := by
    have hc := hm.coeff_natDegree
    rw [hd] at hc
    have hu := q.as_sum_range_C_mul_X_pow
    rw [hd] at hu
    norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,hc,map_one,pow_zero,pow_one,zero_add,mul_one,one_mul] at hu
    simp only [a,b,map_neg]
    linear_combination hu
  have hf : q ∣ C (r2 a b).1*X+C (r2 a b).2 := by
    have hg := remainder a b
    rw [← he] at hg
    simpa using dvd_sub h hg
  have hu := eq_zero_of_dvd_of_natDegree_lt hf (by rw [hd]; compute_degree!)
  have h₁ := congrArg (fun p : ℤ[X] => p.coeff 1) hu
  have h₀ := congrArg (fun p : ℤ[X] => p.coeff 0) hu
  norm_num only [coeff_add,coeff_C_mul,coeff_X,coeff_C,coeff_zero,ite_true,
    ite_false,one_ne_zero,zero_ne_one,mul_zero,mul_one,zero_add,add_zero] at h₁ h₀
  apply no_quadratic a b
  apply Prod.ext
  · have hi := congrArg (Int.castRingHom (ZMod 67)) h₁
    simpa only [r2,map_add,map_sub,map_mul,map_ofNat,map_neg,map_zero] using! hi
  · have hi := congrArg (Int.castRingHom (ZMod 67)) h₀
    simpa only [r2,map_add,map_sub,map_mul,map_ofNat,map_neg,map_zero] using! hi

theorem integral_irreducible : Irreducible integralPoly := by
  obtain ⟨hm,hd⟩ := integral_degree
  have hn : integralPoly ≠ 1 := by intro he; rw [he,natDegree_one] at hd; contradiction
  apply (hm.irreducible_iff_lt_natDegree_lt hn).mpr
  intro q hq hdeg h
  rw [Finset.mem_Ioc,hd] at hdeg
  rcases (show q.natDegree = 1 ∨ q.natDegree = 2 by omega) with hh|hh
  · rw [hq.eq_X_add_C hh] at h
    exact no_linear_dvd (-q.coeff 0) (by rwa [map_neg,sub_neg_eq_add])
  · exact no_quadratic_dvd hq hh h

end J2.TwoSeven
