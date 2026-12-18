module

public import J2.Orbit360.Visible

/-! # A nonzero residue of the squared quotient on the ternary grid -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable [CharZero K]

theorem square : Detects K 1 3 2 := by
  intro A B R J h hn hr he hd
  let u := A.coeff 0
  let v := B.coeff 1
  have ha : A = X^3+C u := by
    ext n
    have h₃ : A.coeff 3 = 1 := by simpa using h.leadA
    by_cases hu : n = 0
    · simp [hu,u]
    by_cases he : n = 3
    · simp [he,h₃]
    have hz : A.coeff n = 0 := by
      rcases le_or_gt n (3*1) with hm|hm
      · exact h.first n hm (by omega)
      exact coeff_eq_zero_of_natDegree_lt (h.da.trans_lt hm)
    simp [coeff_C,hz,hu,he]
  have hb : B = X^4+C v*X^1 := by
    ext n
    have h₄ : B.coeff 4 = 1 := by simpa using h.leadB
    by_cases hu : n = 1
    · simp [hu,v]
    by_cases he : n = 4
    · simp [he,h₄]
    have hz : B.coeff n = 0 := by
      rcases le_or_gt n (4*1) with hm|hm
      · exact h.second n hm (by omega)
      exact coeff_eq_zero_of_natDegree_lt (h.db.trans_lt hm)
    rw [coeff_add,coeff_C_mul_X_pow,coeff_X_pow]
    simp [hz,hu,he]
  have hj : C (12*u-9*v)*X^3+C (3*u*v) = C J := by
    have hh := h.eqn
    rw [ha,hb,pow_one,derivative_add,derivative_add,derivative_X_pow,derivative_X_pow,
      derivative_C,derivative_C_mul,derivative_X] at hh
    norm_num at hh
    rw [← hh]
    simp only [map_sub,map_mul,map_ofNat]
    ring
  have hz := congrArg (fun F : K[X] => F.coeff 3) hj
  have h₀ := congrArg (fun F : K[X] => F.coeff 0) hj
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C] at hz h₀
  norm_num at hz h₀
  let S := C (2*v-2*u)*X^5+C (v^2-u^2)*X^2
  have hs : A^2 ∣ B^2-S := by
    refine ⟨X^2,?_⟩
    rw [ha,hb]
    simp only [S,map_sub,map_mul,map_ofNat,map_pow]
    ring
  have hv : A^2 ∣ R-S := by
    convert dvd_sub hs hd using 1
    ring
  have hh : R-S = 0 := by
    by_contra hh
    have hl := natDegree_le_of_dvd hv hh
    rw [natDegree_pow,h.da] at hl
    suffices (R-S).natDegree < 6 by omega
    apply (natDegree_lt_iff_degree_lt hh).mpr
    apply (degree_lt_iff_coeff_zero _ 6).mpr
    intro n hn
    simp only [coeff_sub,(degree_lt_iff_coeff_zero R 6).mp hr n hn,
      S,coeff_add,coeff_C_mul_X_pow]
    split_ifs <;> first | omega | ring
  rw [sub_eq_zero.mp hh] at he
  simp only [S,coeff_add,coeff_C_mul_X_pow] at he
  norm_num at he
  have hu : u = 0 := by linear_combination hz/3+3*he/2
  exact hn (by simpa [hu] using h₀.symm)

end J2.Orbit360
