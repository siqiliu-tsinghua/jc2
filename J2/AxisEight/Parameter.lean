module

public import J2.AxisEight.Companions

/-! # Every actual pole has a quintic parameter -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

/-- Polynomial constraint on the parameter of a simple pole. -/
def quintic (r : K) := 10*r^5+15*r^4+15*r^3+45*r^2+27

variable [CharZero K]

theorem parameter (hk : k ≠ 0) (hu : u ≠ 0) (hs : 9*v^2 = u^3)
    (ht : 9*k^5+15*u*k^3+15*v*k^2+5*u^2*k+10*v*u = 0) :
    ∃ r : K, quintic r = 0 ∧ u = k^2*r^2 := by
  let w := 3*v/u
  have hw : w*u = 3*v := div_mul_cancel₀ _ hu
  have hu' : u = w^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    linear_combination -hs - (w*u+3*v)*hw
  have hv : v = w^3/3 := by
    rw [hu'] at hw
    linear_combination -hw/3
  let r := w/k
  have hr : w = k*r := (mul_div_cancel₀ _ hk).symm
  refine ⟨r,?_,by rw [hu',hr,mul_pow]⟩
  rw [hu',hv,hr] at ht
  unfold quintic
  apply mul_left_cancel₀ (pow_ne_zero 5 hk)
  linear_combination 3*ht

theorem cubic_parameter (hp : Floor P 3) (hq : Floor Q 3)
    (hP : Bound (axis 0) P 4) (hQ : Bound (axis 0) Q 4)
    (hf : form P 3 = C a*cube k u v) (ha : a ≠ 0) (hu : u ≠ 0) (hk : k ≠ 0)
    (hd : (form P 3).natDegree = 3)
    (hj : jac P Q = MvPolynomial.C J*x K^6) (hn : J ≠ 0) :
    ∃ r : K, quintic r = 0 ∧ u = k^2*r^2 := by
  obtain ⟨s,hs⟩ := hp.strip (i := 1) hq (by decide) (by decide) hd hj (by decide)
  have js := (cut_jac P Q s 1).trans hj
  have h₄ := hp.source hs js (by decide)
  rw [ite_eq_right (by decide)] at h₄
  have ht := hs.grow (cube_four hf ha hu hd h₄)
  have h₅ := hp.source ht js (by decide)
  rw [ite_eq_left (by decide)] at h₅
  have h₀ := form_eval (hQ.sub (hP.C_mul s))
  rw [pow_one] at h₅
  obtain ⟨h₁,h₂⟩ := cube_five hf ha hd h₅ hn h₀
  exact parameter hk hu h₁ h₂

theorem pole_case (hp : Point P z k c m) (hq : Point Q z k c m)
    (hP : Bound (axis 0) P 4) (hQ : Bound (axis 0) Q 4)
    (he : (speed P).rootMultiplicity z = m) (hs : speed P ≠ 0)
    (hk : k ≠ 0) (hc : c ≠ 0) (hj : jac P Q = MvPolynomial.C J*x K^6) (hn : J ≠ 0) :
    ∃ r : K, quintic r = 0 ∧ 3*c = k^2*r^2 := by
  have hl : 0 < m := by
    rw [← he,rootMultiplicity_pos hs]
    by_contra ht
    exact hc (hp.principal.away ht)
  have hm := hp.hi
  have hd := site_degree hs he
  have ht := site_source hj z
  interval_cases m
  · obtain ⟨a,ha,hf⟩ := hp.quadratic hs he
    exact (quadratic_block hp.floor hq.floor hf ha (mul_ne_zero (by norm_num) hc)
      hd ht hn).elim
  · obtain ⟨a,v,ha,hf⟩ := hp.cubic hs he
    exact cubic_parameter hp.floor hq.floor (site_bound hP z) (site_bound hQ z)
      hf ha (mul_ne_zero (by norm_num) hc) hk hd ht hn
  exact (hp.floor.block (i := 1) hq.floor (by decide) (by decide) hd ht hn (by decide)).elim

end J2.AxisEight
