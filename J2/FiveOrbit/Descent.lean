module

public import J2.FiveOrbit.Lift

/-! # The first cubical approximation and the only possible last row for the second -/

@[expose] public section
noncomputable section
namespace J2.FiveOrbit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}
variable {k r s : ℕ}

namespace Stage
variable (h : Stage P Q f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem start : Starts P 9 := Double.Column.starts h.first h.ne h.root

theorem order (hr : PowerRow 3 (y K^k*P^j) i g) (hj : 0 < j)
    (hz : f.rootMultiplicity z = 1) :
    2*j ≤ g.rootMultiplicity z ∨ 5*(3*j) ≤ 3*i+5*g.rootMultiplicity z := by
  have hne : z ≠ 0 := by intro he; rw [he,h.root] at hz; omega
  obtain ⟨U,V,path,hU,t⟩ := (h.chart hz (by decide)).forced (a := 5) (b := 3)
    (by decide +kernel) (by decide) rfl
  have hw : (border (y K^k)).eval z ≠ 0 := by simp [hne]
  simpa only [mul_one] using hr.unit_power path hw (by decide) (by decide) hj
    hU.first t.first (by decide)

theorem size_one (hr : PowerRow 3 (y K^6*P^1) i g) (hi : i < 4) : 19 ≤ g.natDegree := by
  have h₁ := h.orders (l := 2) hr.nz fun z hz => by
    have := h.order hr (by decide) hz
    omega
  have ht := hr.initial_order (n := 3) (m := 5) (by decide) (by decide)
    (h.start.ypow_mul 6 1) (h.central.1.first.ypow_mul 6 1) (by decide)
  rw [row_order_zero] at h₁
  omega

theorem size_two (hr : PowerRow 3 (y K^9*P^2) i g) (hi : i < 6)
    (hd : g.natDegree ≤ 36) (grid : ∀ j, g.coeff j ≠ 0 → ∃ t, 5*t+7*j = i+399) :
    i = 5 ∧ g.natTrailingDegree = 17 := by
  have ht := hr.initial_order (n := 3) (m := 9) (by decide) (by decide)
    (h.start.ypow_mul 9 2) (h.central.1.first.ypow_mul 9 2) (by decide)
  have he : i = 5 := by
    by_contra! he
    have h₁ := h.orders (l := 4) hr.nz fun z hz => by
      have := h.order hr (by decide) hz
      omega
    rw [row_order_zero] at h₁
    omega
  have h₁ := h.orders (l := 3) hr.nz fun z hz => by
    have := h.order hr (by decide) hz
    omega
  rw [row_order_zero] at h₁
  obtain ⟨t,ht'⟩ := grid _ (coeff_natTrailingDegree_ne_zero.mpr hr.nz)
  exact ⟨he,by omega⟩

end Stage

namespace Input
variable (h : Input P Q H f L J a b)
include h

theorem through {L' : K[X]} (hs : Stage (inner P) (outer Q) L' v) (hj : 0 < j)
    (hl : l ≤ 6*(2*j+1)) (ht : 7*(k+j*8) < 5*l)
    (arith : ∀ i z : ℕ, 7*(3*(k+j*8)) < 5*i+7*z →
      i+z+4*j+4*j ≤ 3*(k+j*12) → 2*(k+j*8) ≤ z)
    (test : ∀ {i : ℕ} {g : K[X]}, PowerRow 3 (y K^(3*k)*(inner P)^j) i g →
      5*l+7*g.natDegree ≤ i+7*(3*(k+j*8)) →
      (∀ r, g.coeff r ≠ 0 → ∃ t, 5*t+7*r = i+7*(3*(k+j*8))) → n ≤ i) :
    ∃ T, x K^n ∣ y K^(3*k)*(inner P)^j-T^3 := by
  obtain ⟨S,hS⟩ := h.lift hs hj hl arith
  have hd : (X^k*L'^j).natDegree = k+j*8 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hs.ne),natDegree_X_pow,
      natDegree_pow,hs.degree]
  rw [← h.weighted]
  apply Approx.focus_lift_grid (by decide) (by omega) (h.start k j) (h.weight k j)
    (by decide) ht hd (h.border_child hs k j) hS
  intro i g hr
  rw [h.weighted] at hr
  exact test hr

theorem first_lift {L' : K[X]} (hs : Stage (inner P) (outer Q) L' v) :
    ∃ T, x K^4 ∣ y K^6*inner P-T^3 := by
  rw [← pow_one (inner P)]
  apply h.through (k := 2) (j := 1) (l := 17) hs (by decide) (by decide) (by decide)
    (by intros; omega)
  intro i g hr hd _
  by_contra! hi
  have := hs.size_one hr hi
  omega

end Input

end J2.FiveOrbit
