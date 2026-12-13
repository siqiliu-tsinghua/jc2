module

public import J2.Light.Probe
public import J2.Coefficients.Translation
public import J2.Univariate.Clock

/-! # Differentiation and divisibility under a regular local change of coordinates -/

@[expose] public section
noncomputable section
namespace J2.Light
open MvPolynomial

variable {K : Type*} [Field K] {P Q U I T : Plane K} {n i q a m : ℕ}

theorem Deep.cancel (h : Deep a n (P*Q)) (ha : 0 < a) (hu : (border Q).eval 0 ≠ 0) :
    Deep a n P := by
  obtain ⟨I,hi⟩ := inverse_to ha hu rfl n
  have hh := h.dvd (dvd_mul_right _ I)
  have ht := hi.dvd (dvd_mul_left _ P)
  convert hh.add ht using 1
  ring

namespace Probe
variable (v : Probe K)

theorem dy (ha : 0 < a) (h : Deep a (n+a) (v.app P)) :
    Deep a n (v.app (pderiv 1 P)) := by
  have hx := (x_deep (K := K) a).dvd (dvd_mul_right _ v.I)
  have hh : Deep a n (jac (x K*v.I) (v.app P)) :=
    (Bound.jac hx h).mono (by rw [inward_zero,inward_one]; omega)
  rw [app,jac_subst_right] at hh
  refine Deep.cancel hh ha ?_
  rw [jac_mul_left,jac_x,map_add,map_mul,map_mul,border_x,zero_mul,zero_add,
    border_dy,Polynomial.eval_mul]
  exact mul_ne_zero v.unit v.simple

theorem divides (h : Deep a n (v.app P)) (hb : Bound (axis 1) P m)
    (he : q+a*m ≤ n) : x K^q ∣ P := by
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨T,ht⟩ := ih (by omega)
    have hz : border T = 0 := by
      by_contra hne
      have hh := v.order h ht hne
      have hl := hb.horizontal_degree q
      rw [← Nat.add_zero q,ht,coeffX_pad,coeffX_zero] at hl
      have h₁ := Nat.mul_le_mul_left a ((order_le_degree (border T) v.z).trans hl)
      omega
    rw [ht,pow_succ]
    exact mul_dvd_mul_left _ (x_dvd hz)

end Probe
end J2.Light
