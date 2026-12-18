module

public import J2.Twenty345.ThirdRow.Compare

/-! # The two prescribed upper rows contradict the quintic clock -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.ThirdRow
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {f F p W L : K[X]}
  {a b z J s α A : K} {P Q R : Plane K} {i j k n : ℕ}
variable {U : K[X]}

private theorem incompatible {u : K}
    (hb : b ≠ 0) (hα : 6*α^2-14*α+14 = 0) (hA : A ≠ 0) (hJ : J ≠ 0)
    (h₁ : 2*(9*J)*(50*(-20*A)-A*(-125)) = 10*(3*b+α*b)*u)
    (h₂ : 2*(9*J)*(50*(-34*A*((3+α)*b))-A*(-25*(17*b+9*(α*b)))) =
      10*(15*b^2+12*b*(α*b)+(α*b)^2)*u) : False := by
  have hh : -9000*J*A*b^2 = 0 := by
    linear_combination (15*b^2+12*b*(α*b)+(α*b)^2)*h₁-(3*b+α*b)*h₂-1800*J*A*b^2*hα
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hJ) hA) (pow_ne_zero _ hb) hh

theorem conflict (hb : b ≠ 0) (hα : 6*α^2-14*α+14 = 0) (hA : A ≠ 0) (hJ : J ≠ 0)
    (hd : p.natDegree ≤ 38)
    (h38 : p.coeff 38 = -20*A) (h33 : p.coeff 33 = -34*A*((3+α)*b))
    (he : correction 2 5 (column b (α*b)) U =
      9*C J*(50*p-C A*pole (quintic b) (quintic (α*b)))) : False := by
  obtain ⟨h₁,h₂⟩ := high_correction b (α*b) (degree hd he)
  obtain ⟨W,hw,hv⟩ := high_pole b (α*b)
  have hw' (n : ℕ) (hn : 29 ≤ n) : W.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [he,hv] at h₁ h₂
  simp only [mul_assoc (9:K[X]),coeff_ofNat_mul,coeff_C_mul,coeff_sub,coeff_add,
    coeff_X_pow,h38,h33,hw' 38 (by decide),hw' 33 (by decide)] at h₁ h₂
  norm_num at h₁ h₂
  apply incompatible (u := U.coeff 4) hb hα hA hJ
  · linear_combination h₁
  · linear_combination h₂

end J2.Twenty345.ThirdRow
