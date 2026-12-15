module

public import J2.LightEight.Quadratic

/-! # Only a constant remains in the centered quadratic correction -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z s h g d₀ d₁ ε : K}

theorem rho_short (h : F.natDegree+1 < 2*k) : rho k F = 0 := by
  rw [rho_low (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

theorem rho_lower (n : ℕ) (F : K[X]) : rho (n+1) (span K*F) = rho n F := by
  simpa [Nat.add_comm] using rho_shift F 1 n

theorem cross (w : K) : (X-C w)*mid w = span K-C (prod w) := by
  simp only [mid,span,prod,map_mul,map_sub,map_one]
  ring

def quad (w b x g : K) :=
  C x*mid w^2+span K*(C (prod w*g)+C b*mid w^2)

namespace Agree
variable (o : Agree w b t E F G H x y)
include o

theorem factor₂ : ∃ L : K[X], L.natDegree ≤ 2 ∧
    row₂ w F G = C x*mid w^2+span K*(L+C b*mid w^2) := by
  let P := row₂ w F G-(C x*mid w^2+span K*(C b*mid w^2))
  have hh : span K ∣ P := by
    apply at_both <;> simp [P,row₂,var₂,mid,span,o.zero,o.one,o.second₀,o.second₁] <;> ring
  obtain ⟨L,hL⟩ := hh
  refine ⟨L,span_degree_le ?_,?_⟩
  · rw [← hL]
    unfold P row₂
    compute_degree
    all_goals have := o.variance; have := mid_degree w; have := span_degree (K := K); omega
  · unfold P at hL
    linear_combination hL

theorem panel : ∃ g, row₂ w F G = quad w b x g := by
  obtain ⟨L,hd,hL⟩ := o.factor₂
  have hv : ∀ i < 2, rho 2 ((X-C w)^i*((X-C w)*L)) = 0 := by
    intro i hi
    have hh := o.second21 hi
    let R := (X-C w)^i*(C x*(X-C w)*mid w^2-C b*span K*C (prod w)*mid w)
    have hR : R.natDegree+1 < 2*3 := by
      suffices R.natDegree ≤ 4 by omega
      unfold R
      compute_degree
      all_goals have := mid_degree w; have := span_degree (K := K); omega
    have he : (X-C w)^i*((X-C w)*row₂ w F G-C b*span K^2*mid w) =
        span K*((X-C w)^i*((X-C w)*L))+R := by
      unfold R
      rw [hL]
      linear_combination (X-C w)^i*C b*span K*mid w*cross w
    rw [he,map_add,rho_lower 2,rho_short hR,add_zero] at hh
    exact hh
  have ht : ((X-C w)^1*L).natDegree ≤ 1+0 := by
    rw [pow_one]
    apply trimAt (j := 2) (w := w) (k := 2) _ rfl hv
    compute_degree
    all_goals omega
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (short_of_shift ht))
  refine ⟨L.coeff 0/prod w,?_⟩
  rw [hL,quad,mul_div_cancel₀ _ o.ne]
  exact congrArg (fun D => C x*mid w^2+span K*(D+C b*mid w^2)) he

end Agree

end J2.LightEight
