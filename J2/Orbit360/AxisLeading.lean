module

public import J2.Orbit360.AxisBounds
public import J2.FiveEight.Parity

/-! # The first and third odd coefficients on the axis -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial

namespace Quint
variable {K : Type*} [Field K] {p q r u w v f g l h P Q R S T : K[X]}
    {a b c d e t z : K} {n m i j k s : ℕ}

open J2.FiveEight

theorem Near.high (x : Near p q r) (hp : p.natDegree = 6) (hq : q.natDegree = 10) :
    ∃ a : K, (q^3-p^5-C a*(p^3*q)-r).natDegree ≤ 26 := by
  induction x with
  | base => exact ⟨0,by simp⟩
  | @sub r i j x hn z ih =>
    obtain ⟨a,ha⟩ := ih
    by_cases ht : 6*i+10*j ≤ 26
    · refine ⟨a,?_⟩
      rw [show q^3-p^5-C a*(p^3*q)-(r-C z*(p^i*q^j)) =
        q^3-p^5-C a*(p^3*q)-r+C z*(p^i*q^j) by ring]
      exact natDegree_add_le_of_degree_le ha ((natDegree_C_mul_le ..).trans
        (natDegree_mul_le.trans (by rw [natDegree_pow,natDegree_pow,hp,hq]; omega)))
    obtain ⟨rfl,rfl⟩ : i = 3 ∧ j = 1 := by omega
    refine ⟨a+z,?_⟩
    rwa [map_add,show q^3-p^5-(C a+C z)*(p^3*q)-(r-C z*(p^3*q^1)) =
      q^3-p^5-C a*(p^3*q)-r by ring]

theorem odd_balance (hp : p.coeff 0 ≠ 0) (_hq : q.coeff 0 ≠ 0)
    (hp' : EvenBelow p i) (hq' : EvenBelow q i)
    (hi : i%2 = 1) (he : q.coeff 0^3 = p.coeff 0^5) (hh : (q^3).coeff i = (p^5).coeff i) :
    3*q.coeff i*p.coeff 0 = 5*p.coeff i*q.coeff 0 := by
  have h₁ := hp'.power hi 5
  have h₂ := hq'.power hi 3
  rw [he,hh] at h₂
  norm_num at h₁ h₂
  apply mul_right_cancel₀ (pow_ne_zero 5 hp)
  linear_combination q.coeff 0*h₁ - p.coeff 0*h₂

theorem AxisZero.three (h : AxisZero p q) (hp : p.natDegree = 6) (hq : q.natDegree = 10)
    (hp' : EvenBelow (reflect 6 p) 3) (hq' : EvenBelow (reflect 10 q) 3) :
    2*(reflect 6 p).coeff 3*(reflect 10 q).coeff 0 =
      (reflect 10 q).coeff 3*(reflect 6 p).coeff 0 := by
  obtain ⟨R,hR,h₉,L,hL⟩ := h
  have hd := Poles.Square.quotient_bound hq (by decide)
    (n := 2) (by rw [natDegree_pow,hp] : (p^2).natDegree = 10+2) hR hL
  have hh := first_odd (base_ne hq (by decide)) (base_ne hp (by decide))
    hq' hp' (p := 1) (q := 2) (L := reflect 2 L) (by decide)
    ((natDegree_reflect_le.trans (max_le (le_refl 2) hd)).trans_lt (by decide)) (by
      intro i hi
      rw [pow_one,← reflect_power hp.le,← reflect_mul _ _ hq.le hd,
        coeff_reflect,coeff_reflect,revAt_le (by omega),← hL,coeff_sub]
      have hv : R.coeff (10+2-i) = 0 := by
        rcases hi.eq_or_lt with rfl|hi
        · exact h₉
        exact (degree_lt_iff_coeff_zero R 10).mp hR _ (by omega)
      rw [hv,sub_zero])
  simpa using hh

variable [CharZero K]

theorem gaps (x : Near p q r) (hp : p.natDegree = 6) (hq : q.natDegree = 10)
    (hd : p.coeff 5 = 0) (hr : r.natDegree ≤ 14) (h : AxisZero p q) :
    q.coeff 10^3 = p.coeff 6^5 ∧ q.coeff 9 = 0 ∧ p.coeff 3 = 0 ∧ q.coeff 7 = 0 := by
  obtain ⟨a,ha⟩ := x.high hp hq
  have hl : (q^3-p^5-C a*(p^3*q)).natDegree ≤ 26 := by
    simpa only [sub_add_cancel] using natDegree_add_le_of_degree_le ha (hr.trans (by decide))
  have hm (i : ℕ) (hi : i ≤ 3) :
      ((reflect 10 q)^3).coeff i - ((reflect 6 p)^5).coeff i = a*(p^3*q).coeff (30-i) := by
    have ht := coeff_eq_zero_of_natDegree_lt (hl.trans_lt (show 26 < 30-i by omega))
    rw [coeff_sub,coeff_sub,coeff_C_mul,sub_eq_zero] at ht
    rw [← reflect_power hp.le,← reflect_power hq.le,coeff_reflect,coeff_reflect,
      revAt_le (by omega)]
    exact ht
  have hb : (p^3*q).natDegree ≤ 28 := natDegree_mul_le.trans (by rw [natDegree_pow,hp,hq])
  have h₀ := hm 0 (by decide)
  have h₁ := hm 1 (by decide)
  rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by decide : 28 < 30-0)),mul_zero,
    sub_eq_zero,pow_base,pow_base] at h₀
  rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by decide : 28 < 30-1)),mul_zero,sub_eq_zero] at h₁
  have an := base_ne hp (by decide)
  have bn := base_ne hq (by decide)
  have h₂ := odd_balance an bn (by intro _ _ _; omega) (by intro _ _ _; omega)
    (by decide : 1%2 = 1) h₀ h₁
  have hd' : (reflect 6 p).coeff 1 = 0 := by rw [coeff_reflect,revAt_le (by decide)]; exact hd
  have h₉ : (reflect 10 q).coeff 1 = 0 := by
    rw [hd',mul_zero,zero_mul] at h₂
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right an)).resolve_left (by norm_num)
  have hP : EvenBelow (reflect 6 p) 3 := by intro i hi ho; rwa [show i = 1 by omega]
  have hQ : EvenBelow (reflect 10 q) 3 := by intro i hi ho; rwa [show i = 1 by omega]
  have hv := (hP.pow 3).mul hQ 1 (by decide) rfl
  rw [← reflect_power hp.le,
    ← reflect_mul _ _ (by rw [natDegree_pow,hp] : (p^3).natDegree ≤ 3*6) hq.le,
    coeff_reflect,revAt_le (by decide)] at hv
  have ht := hm 3 le_rfl
  change (p^3*q).coeff (30-3) = 0 at hv
  rw [hv,mul_zero,sub_eq_zero] at ht
  have hr' := odd_balance an bn hP hQ rfl h₀ ht
  have ht' := h.three hp hq hP hQ
  have h₃ : (reflect 6 p).coeff 3 = 0 := by
    apply mul_right_cancel₀ bn
    linear_combination hr'+3*ht'
  have h₇ : (reflect 10 q).coeff 3 = 0 := by
    apply mul_right_cancel₀ an
    rw [h₃] at ht'
    linear_combination -ht'
  simp only [coeff_reflect,revAt_le (by decide : 0 ≤ 10),revAt_le (by decide : 0 ≤ 6),
    revAt_le (by decide : 3 ≤ 6),revAt_le (by decide : 3 ≤ 10),
    revAt_le (by decide : 1 ≤ 10)] at h₀ h₉ h₃ h₇
  exact ⟨h₀,h₉,h₃,h₇⟩

end Quint

end J2.Orbit360
