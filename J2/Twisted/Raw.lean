module

public import J2.GD.Flux.Transport
public import J2.Coefficients.Scale

/-! # Polynomial inputs to the bracket after clearing a leading power -/

@[expose] public section
noncomputable section
namespace J2.Twisted

variable {K : Type*} [Field K] {P Q : Plane K} {e d n : ℕ} {h f : Polynomial K}

structure Part (P : Plane K) (e d : ℕ) (h : Polynomial K) : Prop where
  bound : Bound (axis 0) P (↑(e*d:ℕ))
  lead : ∃ z : K, z ≠ 0 ∧ coeffX P (e*d) = Polynomial.C z*h^(2*(e*d)-e)
  dvd : ∀ i : ℕ, h^(2*i-e) ∣ coeffX P i

open MvPolynomial in
structure Raw (P Q : Plane K) (d : ℕ) (h : Polynomial K) : Prop where
  left : Part P 2 d h
  right : Part Q 3 d h
  cap : (coeffX P (2*d-1)).natDegree ≤ 12
  source : ∃ A B D : K, A ≠ 0 ∧ B ≠ 0 ∧ jac P Q = C A*x K^2 + C B*y K + C D

open Polynomial

abbrev quad (K : Type*) [Field K] : Polynomial K := X^2-1

theorem quad_monic : (quad K).Monic := by
  simpa [quad] using monic_X_pow_sub_C (1:K) (by decide : (2:ℕ) ≠ 0)

theorem quad_degree : (quad K).natDegree = 2 := by
  simpa [quad] using natDegree_X_pow_sub_C (n := 2) (r := (1:K))

theorem scalar_of_dvd (hf : f ≠ 0) (hd : h ∣ f) (hb : f.natDegree ≤ h.natDegree) :
    ∃ z : K, z ≠ 0 ∧ f = C z*h := by
  obtain ⟨u,rfl⟩ := hd
  obtain ⟨hh,hu⟩ := mul_ne_zero_iff.mp hf
  rw [natDegree_mul hh hu] at hb
  have he := eq_C_of_natDegree_eq_zero (show u.natDegree = 0 by omega)
  refine ⟨u.coeff 0,fun hz => hu (he.trans (by rw [hz,map_zero])),?_⟩
  exact (congrArg (h*·) he).trans (mul_comm _ _)

theorem single_dvd (h : Bound (dir 2 (-1)) P e) (i : ℕ) :
    (X:Polynomial K)^(2*i-e) ∣ coeffX P i := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have := h _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at this
  omega

theorem center_dvd {z : K} (h : Bound (dir 2 (-1)) (Residue.center z P) e) (i : ℕ) :
    (X-C z)^(2*i-e) ∣ coeffX P i := by
  obtain ⟨F,hF⟩ := single_dvd h i
  rw [coeffX_center] at hF
  have h₁ := congrArg (fun p : Polynomial K => p.comp (X-C z)) hF
  simp only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at h₁
  exact ⟨_,h₁⟩

theorem quad_dvd [CharZero K] (h₁ : Bound (dir 2 (-1)) (Residue.center 1 P) e)
    (h₂ : Bound (dir 2 (-1)) (Residue.center (-1) P) e) (i : ℕ) :
    quad K^(2*i-e) ∣ coeffX P i := by
  have hc := Residue.coprime_linear (v := X-C (-1:K)) (z := 1) (by norm_num)
  have he : quad K = (X-C 1)*(X-C (-1:K)) := by simp [quad]; ring
  rw [he,mul_pow]
  exact hc.pow.mul_dvd (center_dvd h₁ _) (center_dvd h₂ _)

theorem row_cap (h : Bound (dir 1 2) P (↑(e*14:ℕ))) {i k : ℕ} (hk : e*14 ≤ i+2*k+1) :
    (coeffX P i).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have := h _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at this
  omega

theorem two [CharZero K] (h₁ : Bound (dir 2 (-1)) (Residue.center 1 P) e)
    (h₂ : Bound (dir 2 (-1)) (Residue.center (-1) P) e)
    (h : Bound (dir 1 2) P (↑(e*14:ℕ))) (hn : coeffX P (e*2) ≠ 0) :
    Part P e 2 (quad K) := by
  have hd := quad_dvd h₁ h₂
  refine ⟨bound_of_coeffX ?_,scalar_of_dvd hn (hd _) ?_,hd⟩
  · intro i hi
    by_contra hz
    have ht := natDegree_le_of_dvd (hd i) hz
    rw [natDegree_pow,quad_degree] at ht
    have hne : entry P i (coeffX P i).natDegree ≠ 0 := by
      rw [← coeffX_coeff,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hz
    have hw := h _ (MvPolynomial.mem_support_iff.mpr hne)
    rw [wt_dir,idx_left,idx_right] at hw
    omega
  · rw [natDegree_pow,quad_degree]
    exact row_cap h (by omega)

end J2.Twisted
