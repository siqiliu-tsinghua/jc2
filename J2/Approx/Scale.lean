module

public import J2.Approx.PowerZoom

/-! # Transporting approximate powers and their errors under a scalar change -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K] {P S : Plane K} {g : Polynomial K}
    {q n : ℕ} {a : K}

theorem Approx.scale (hs : x K^q ∣ P-S^n) (hn : 0 < n) (a : K) :
    ∃ T, x K^q ∣ MvPolynomial.C a*P-T^n := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  refine ⟨MvPolynomial.C c*S,?_⟩
  rw [mul_pow,← map_pow,hc,← mul_sub]
  exact dvd_mul_of_dvd_right hs _

theorem PowerRow.scale (h : PowerRow n P q g) (hn : 0 < n) (ha : a ≠ 0) :
    PowerRow n (MvPolynomial.C a*P) q (C a*g) := by
  obtain ⟨S,T,hS,hT⟩ := h.repr
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  refine ⟨h.pos,mul_ne_zero (C_ne_zero.mpr ha) h.nz,MvPolynomial.C c*S,MvPolynomial.C a*T,?_,?_⟩
  · rw [mul_pow,← map_pow,hc,← mul_sub,hS,mul_left_comm]
  rw [map_mul,border_C,hT]

end J2
