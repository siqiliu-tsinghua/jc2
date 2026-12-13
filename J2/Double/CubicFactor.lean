module

public import J2.Double.Cubic

/-! # Factoring the first two equations of the cubic remainder -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Double.Cubic

variable {K : Type*} [Field K] {A B U V W : Polynomial K}

theorem cubic_relation (hr : rem2 A U V W = 0) (hs : rem1 A B U V W = 0) :
    V^3+A*U^2*V+B*U^3 = 0 := by
  unfold rem2 at hr
  unfold rem1 at hs
  linear_combination V*hr - U*hs

/-- A rational root of the monic cubic is polynomial. -/
theorem cubic_dvd (hu : U ≠ 0) (he : V^3+A*U^2*V+B*U^3 = 0) : U ∣ V := by
  obtain ⟨u,v,c,hc,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors U hu V
  have ht := pow_ne_zero 3 (left_ne_zero_of_mul hu)
  have hd : u ∣ v^3 := by
    refine ⟨-(A*u*v+B*u^2),?_⟩
    apply mul_left_cancel₀ ht
    linear_combination he
  exact mul_dvd_mul_left c (hc.pow_right.isUnit_of_dvd hd).dvd

theorem factor (hu : U ≠ 0) (hr : rem2 A U V W = 0) (hs : rem1 A B U V W = 0) :
    ∃ t : Polynomial K, V = U*t ∧ t^3+A*t+B = 0 ∧ 2*W = U*(A-t^2) ∧
      4*rem0 B U V W = (U*(A+3*t^2))^2 := by
  have he := cubic_relation hr hs
  obtain ⟨t,rfl⟩ := cubic_dvd hu he
  have h₁ : t^3+A*t+B = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hu)
    linear_combination he
  have h₂ : 2*W = U*(A-t^2) := by
    unfold rem2 at hr
    apply mul_left_cancel₀ hu
    linear_combination hr
  refine ⟨t,rfl,h₁,h₂,?_⟩
  unfold rem0
  linear_combination (2*W+U*(A-t^2))*h₂ - 8*U^2*t*h₁

theorem border_form {S T L : Plane K} {d γ i j t : ℕ} {G : Polynomial K} {J : K}
    (h : Small d 3 γ i j t S T L G J) :
    border S = X^3 + C ((slice S 1).eval 0)*X + C ((slice S 0).eval 0) := by
  ext n
  rw [← slice_border,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X,coeff_C]
  by_cases hn : n ≤ 3
  · interval_cases n <;> simp [s2 h,h.s_top]
  · rw [h.s_high (by omega),eval_zero,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),zero_add,zero_add]

end J2.Double.Cubic
