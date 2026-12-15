module

public import J2.Sixteen.Cases
public import J2.Cluster.Adjacent
public import J2.Poles.DoubleHeight
public import J2.Poles.OuterClock

/-! # Orders divisible by ten on the parent and by twenty above six fifths -/

@[expose] public section
noncomputable section
namespace J2.Sixteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}
    {W : Weight} {A : ℤ}

namespace Column
variable (h : Column P Q R f J b)
include h

theorem primary : Orders P 40 60 4 := by
  have hp : border P ≠ 0 := h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)
  have hq : border Q ≠ 0 := h.second.trans_ne (pow_ne_zero _ h.monic.ne_zero)
  refine Poles.orders hp hq ?_ ?_ (by decide) (by decide) ?_ h.jn rfl h.equation
  all_goals rw [h.first]
  all_goals simp only [order_pow h.monic.ne_zero,h.root,natDegree_pow,h.degree]
  all_goals decide

theorem tens (hx : 0 < W 0) (hy : 0 < W 1) (ha : W 0*40 < A)
    (ht : Top W P A) (z : K) : 10 ∣ (faceCol W A P).rootMultiplicity z := by
  have hh := (h.primary hy hx.ne' ha ht z).2
  norm_num at hh
  omega

end Column

namespace Fifth
variable (h : Fifth P Q R H f L J b)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem shear (hi : 1 < i) (ht : i ≤ 6) (u : K) :
    Fifth (subst (x K) (shiftY i u) P) (subst (x K) (shiftY i u) Q)
      (subst (x K) (shiftY i u) R) H f L J b :=
  ⟨h.toColumn.shear (by omega) ht u,h.toOnSlope.shear (by decide) hi u,
    h.placed.shear (by omega) u,h.orbits,h.orders⟩

omit [IsAlgClosed K] [CharZero K] in
theorem vertex : idx 0 40 ∈ P.support := by
  have hv := h.table.monic.border_top
  rw [border_coeff] at hv
  exact MvPolynomial.mem_support_iff.mpr (hv.trans_ne one_ne_zero)

theorem secondary : Orders (focus 6 5 32 P) 8 12 14 := by
  obtain ⟨hm,hd,⟨α,ha,hu⟩,⟨β,hb,hv⟩⟩ := h.split.normalized h.tie
  obtain ⟨J',hj,he⟩ := Cluster.source (h.at_zero h.root (by decide)) h.tie h.cut
  have hp := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 2 hm.ne_zero)
  have hq := mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero 3 hm.ne_zero)
  refine Poles.orders (hu.trans_ne hp) (hv.trans_ne hq) ?_ ?_ (by decide) (by decide) ?_ hj rfl he
  all_goals simp only [hu,rootMultiplicity_mul hp,rootMultiplicity_C,order_pow hm.ne_zero,
    natDegree_C_mul ha,natDegree_pow,hd,h.orbits.order_zero]
  all_goals decide

theorem twenties (hx : 0 < W 0) (hy : 6*W 0 < 5*W 1) (ha : W 0*40 < A)
    (ht : Top W P A) (z : K) : 20 ∣ (faceCol W A P).rootMultiplicity z := by
  have := h.toColumn.tens hx (by omega) ha ht z
  have hh := (h.secondary.focus h.tie.first (by decide) hx.ne' (by norm_num; omega)
    (by norm_num; omega) ht z).2
  norm_num at hh
  omega

end Fifth

end J2.Sixteen
