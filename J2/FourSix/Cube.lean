module

public import J2.FourSix.Quadratic

/-! # The cubic obstruction over an arbitrary characteristic-zero field -/

@[expose] public section
noncomputable section
namespace J2.FourSix
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V T R : Plane K} {z b J : K} {f g : K[X]}
  {m n q : ℕ}
  {a c p : K}

theorem row_le (h : x K^m ∣ x K^n*P) (hp : border P ≠ 0) : m ≤ n := by
  by_contra! hlt
  exact hp (Polynomial.ext fun j => (entry_row P n j).symm.trans (x_dvd_entry h hlt j))

theorem cube_row (h : R^3 = x K^m*P) : ∃ f : K[X], border P = f^3 := by
  by_cases hp : border P = 0
  · exact ⟨0,by simp [hp]⟩
  have hn : R ≠ 0 := by
    intro hz
    have := mul_ne_zero (pow_ne_zero m (show x K ≠ 0 from MvPolynomial.X_ne_zero _))
      (show P ≠ 0 from fun he => hp (by rw [he,map_zero]))
    exact this (by rw [← h,hz]; simp)
  obtain ⟨n,S,he,hs⟩ := first_nonzero_row hn
  rw [he,mul_pow,← pow_mul] at h
  have h₁ := row_le (m := n*3) ⟨_,h.symm⟩ hp
  have h₂ := row_le (m := m) (n := n*3) (P := S^3) ⟨P,h⟩ (by rw [map_pow]; exact pow_ne_zero _ hs)
  rw [le_antisymm h₁ h₂] at h
  have hh := mul_left_cancel₀ (pow_ne_zero m (show x K ≠ 0 from MvPolynomial.X_ne_zero _)) h
  exact ⟨border S,by rw [← hh,map_pow]⟩

theorem small_row (ha : a ≠ 0) (hg : g ≠ 0) (hd : g.natDegree < 2)
    (h : f^3 = C a*(X+C b)^4*g) : False := by
  classical
  have he : X+C b = X-C (-b) := by simp
  rw [he] at h
  have hn := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 4 (X_sub_C_ne_zero (-b)))
  have hf : f ≠ 0 := fun hz => mul_ne_zero hn hg (by rw [← h,hz]; simp)
  have hs := congrArg (rootMultiplicity (-b)) h
  rw [order_pow hf,rootMultiplicity_mul (mul_ne_zero hn hg),rootMultiplicity_mul hn,
    rootMultiplicity_C,order_pow (X_sub_C_ne_zero _),rootMultiplicity_X_sub_C,ite_eq_left rfl] at hs
  have := order_le_degree g (-b)
  omega

variable [CharZero K]

theorem cubic (ha : a ≠ 0) (hb : b ≠ 0)
    (h : f^3 = C a*(X+C b)*X^2+C c) : False := by
  have hd : f.natDegree ≤ 1 := by
    have he := (congrArg natDegree h).le.trans (natDegree_add_le _ _)
    have hl := natDegree_mul_le (p := C a*(X+C b)) (q := X^2)
    rw [natDegree_C_mul ha,natDegree_X_add_C,natDegree_X_pow] at hl
    rw [natDegree_pow,natDegree_C] at he
    omega
  let u := f.coeff 1
  let v := f.coeff 0
  have h₃ : C (u^3)*X^3 + C (3*u^2*v)*X^2 + C (3*u*v^2)*X + C (v^3) =
      C a*X^3 + C (a*b)*X^2 + C c := by
    rw [eq_X_add_C_of_natDegree_le_one hd] at h
    simp only [u,v,map_pow,map_mul,map_ofNat]
    linear_combination h
  have h₁ := congrArg (fun g : K[X] => g.coeff 1) h₃
  have h₂ := congrArg (fun g : K[X] => g.coeff 2) h₃
  simp only [coeff_add,coeff_mul_X,coeff_C_mul_X_pow,coeff_C] at h₁ h₂
  norm_num at h₁ h₂
  apply mul_ne_zero ha hb
  rw [← h₂]
  rcases h₁ with h|h <;> rw [h] <;> ring

theorem shifted_cube (ha : a ≠ 0) (hb : b ≠ 0)
    (h : f^3 = C a*(X+C b)^4*X^2+C c*(X+C b)^3) : False := by
  have hd : X+C b ∣ f := by
    rw [show X+C b = X-C (-b) by simp,dvd_iff_isRoot,IsRoot.def]
    apply eq_zero_of_pow_eq_zero (n := 3)
    rw [← eval_pow,h]
    simp
  obtain ⟨g,rfl⟩ := hd
  apply cubic (f := g) (c := c) ha hb
  apply mul_left_cancel₀ (pow_ne_zero 3 (X_add_C_ne_zero b))
  rw [mul_pow] at h
  linear_combination h

end J2.FourSix
