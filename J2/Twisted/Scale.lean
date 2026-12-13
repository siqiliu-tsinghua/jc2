module

public import J2.Twisted.Raw

/-! # Clearing the leading polynomial and remembering the small coefficients -/

@[expose] public section
noncomputable section
namespace J2.Twisted
open MvPolynomial

variable {K : Type*} [Field K] {P Q U : Plane K} {e d n i : ℕ} {h : Polynomial K}

structure Scaled (P U : Plane K) (e d : ℕ) (h : Polynomial K) : Prop where
  monic : MonicY U (e*d)
  eqn : scaleY (h^2) U = along h^e*P

theorem Part.scale (hp : Part P e d h) (he : 1 ≤ d) (hh : h ≠ 0) :
    ∃ (U : Plane K) (a : K), a ≠ 0 ∧ Scaled (C a*subst (y K) (x K) P) U e d h := by
  obtain ⟨z,hz,h₀⟩ := hp.lead
  let F := C z⁻¹*subst (y K) (x K) P
  have hs (j : ℕ) : slice F j = Polynomial.C z⁻¹ * coeffX P j := slice_scale _ _ _
  have ht : Bound (axis 1) F (↑(e*d:ℕ)) := by
    apply horizontal_bound
    intro j hj
    rw [hs,hp.bound.coeffX_zero hj,mul_zero]
  have hb : Bound (axis 1) (along (h^e)*F) (↑(e*d:ℕ)) := by
    simpa using (along_bound (h^e)).mul ht
  have hd (j : ℕ) : (h^2)^j ∣ slice (along (h^e)*F) j := by
    rw [← pow_mul,slice_along_mul,hs]
    apply (pow_dvd_pow _ (show 2*j ≤ e+(2*j-e) by omega)).trans
    rw [pow_add]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (hp.dvd _) _)
  obtain ⟨U,hu⟩ := scaleY_dvd (pow_ne_zero 2 hh) hb (fun j _ => hd j)
  have hc (j : ℕ) : (h^2)^j * slice U j = h^e * slice F j := by
    rw [← slice_scaleY,hu,slice_along_mul]
  refine ⟨U,z⁻¹,inv_ne_zero hz,⟨?_,?_⟩,by rw [← map_pow]; exact hu⟩
  · apply horizontal_bound
    intro j hj
    exact (mul_eq_zero.mp ((hc j).trans (by rw [ht.slice_zero hj,mul_zero]))).resolve_left
      (pow_ne_zero _ (pow_ne_zero _ hh))
  · have he' := Nat.le_mul_of_pos_right e he
    apply mul_left_cancel₀ (pow_ne_zero (e*d) (pow_ne_zero 2 hh))
    rw [hc,hs,h₀,← mul_assoc (Polynomial.C _),← map_mul,inv_mul_cancel₀ hz,map_one,
      one_mul,← pow_add,Nat.add_sub_of_le (by omega),← pow_mul,mul_one]

theorem Scaled.row (hp : Scaled P U e d h) (i : ℕ) :
    h^(2*i) * slice U i = h^e * slice P i := by
  rw [pow_mul,← slice_scaleY,hp.eqn,← map_pow,slice_along_mul]

theorem Scaled.zero (hp : Scaled P U e d h) (hh : h ≠ 0) (hz : h.eval 0 = 0) (hi : 2*i < e) :
    (border U).coeff i = 0 := by
  have he := hp.row i
  have hr : slice U i = h^(e-2*i)*slice P i := by
    apply mul_left_cancel₀ (pow_ne_zero (2*i) hh)
    rw [he,← mul_assoc,← pow_add,Nat.add_sub_of_le hi.le]
  rw [← slice_border,hr,Polynomial.eval_mul,Polynomial.eval_pow,hz,zero_pow (by omega),zero_mul]

theorem Scaled.cap {a : K} (hp : Scaled (C a*subst (y K) (x K) P) U 2 2 h)
    (hd : h.natDegree = 2) (hb : (coeffX P (2*2-1)).natDegree ≤ 12) :
    (slice U 3).natDegree ≤ 4 := by
  have he := hp.row 3
  rw [slice_scale] at he
  by_cases hz : slice U 3 = 0
  · simp [hz]
  have hh : h ≠ 0 := by intro h₀; simp [h₀] at hd
  have ht := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_mul (pow_ne_zero _ hh) hz,Polynomial.natDegree_pow,hd] at ht
  have hv := ht.le.trans Polynomial.natDegree_mul_le
  have hw := hv.trans (Nat.add_le_add_left Polynomial.natDegree_mul_le _)
  rw [Polynomial.natDegree_pow,hd,Polynomial.natDegree_C] at hw
  change (slice (subst (y K) (x K) P) 3).natDegree ≤ 12 at hb
  omega

end J2.Twisted
