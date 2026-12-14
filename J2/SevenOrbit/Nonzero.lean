module

public import J2.SevenOrbit.Terminal
public import J2.Quartic.Plane

/-! # A simple Jacobian zero rules out an exact cusp on the first row -/

@[expose] public section
noncomputable section
namespace J2.SevenOrbit
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {J a b c : K}
  {p q U V A B T : Polynomial K}

def defect (p q : Polynomial K) := 2*p*derivative q-3*q*derivative p

theorem jac_rows (he : jac P Q = MvPolynomial.C J*x K^1) :
    ∃ U V A B : Polynomial K, U*derivative (border Q)-derivative (border P)*V = 0 ∧
    U*derivative V-derivative U*V+2*A*derivative (border Q)-2*derivative (border P)*B = C J := by
  rw [mul_comm,← vertical_C] at he
  have h₀ := congrArg (fun T => coeffX T 0) he
  have h₁ := congrArg (fun T => coeffX T 1) he
  simp only [coeffX_x_vertical] at h₀ h₁
  simp only [jac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_dx] at h₀ h₁
  norm_num at h₀ h₁
  exact ⟨coeffX P 1,coeffX Q 1,coeffX P 2,coeffX Q 2,
    by linear_combination h₀,by linear_combination h₁⟩

variable [CharZero K]

theorem parametrize (hp : 2 < p.natDegree) (hq : q ≠ 0) (hd : defect p q = 0) :
    ∃ (T : Polynomial K) (c : K), c ≠ 0 ∧ T^2 = C c*p ∧ 2*derivative q = 3*T*derivative p := by
  have h₀ : p ≠ 0 := ne_zero_of_natDegree_gt (by omega)
  have ht : RowRel 2 3 p q := by
    norm_num [RowRel]
    exact sub_eq_zero.mp hd
  obtain ⟨c,hc,he⟩ := ht.proportional (by decide) h₀ hq (by omega)
  change q^2 = C c*p^3 at he
  have hm : p^2 ∣ q^2 := by
    rw [he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _
  obtain ⟨T,hT⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hm
  refine ⟨T,c,hc,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
    rw [← mul_pow,← hT,he]; ring
  apply mul_left_cancel₀ h₀
  unfold defect at hd
  rw [hT] at hd ⊢
  linear_combination hd

theorem obstruction (hp : 2 < p.natDegree) (hq : q ≠ 0) (hj : J ≠ 0)
    (h₀ : U*derivative q-derivative p*V = 0)
    (h₁ : U*derivative V-derivative U*V+2*A*derivative q-2*derivative p*B = C J) :
    defect p q ≠ 0 := by
  intro hd
  obtain ⟨T,c,hc,ht,hq'⟩ := parametrize hp hq hd
  have hd' := congrArg natDegree ht
  rw [natDegree_pow,natDegree_C_mul hc] at hd'
  have hn : derivative p ≠ 0 := by intro he; have := derivative_eq_zero.mp he; omega
  have hv : 2*V = 3*T*U := by
    apply mul_left_cancel₀ hn
    linear_combination U*hq' - 2*h₀
  have hu := congrArg derivative hv
  rw [derivative_mul,derivative_ofNat,zero_mul,zero_add,derivative_mul,
    derivative_mul,derivative_ofNat,zero_mul,zero_add] at hu
  have he := congrArg derivative ht
  rw [pow_two,derivative_mul,derivative_mul,derivative_C,zero_mul,zero_add] at he
  have hh : derivative T ∣ C (2*c*J) := by
    refine ⟨3*C c*U^2+(6*A*T-4*B)*(2*T),?_⟩
    rw [map_mul,map_mul,map_ofNat]
    linear_combination C c*(U*hu-derivative U*hv-2*h₁+2*A*hq') -
      (6*A*T-4*B)*he
  have hd₀ := natDegree_le_of_dvd hh (C_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hc) hj))
  rw [natDegree_derivative,natDegree_C] at hd₀
  omega

end J2.SevenOrbit
