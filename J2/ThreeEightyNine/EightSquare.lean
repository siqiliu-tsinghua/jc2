module

public import J2.ThreeEightyNine.EightThin
public import J2.Minors.Augmented

/-! # Four vanishing square moments in the case of three nines -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ} {F L W D : K[X]} {c z : K}

open scoped Classical
namespace Three

omit [CharZero K] [IsAlgClosed K] in
theorem series_coeff (T : ℕ → Plane K) (H : K[X]) (i : ℕ) :
    (Moment.functional (forward T 66) H).coeff i = row T i H := by
  induction H using Polynomial.induction_on' with
  | add U V hu hv => rw [map_add,coeff_add,hu,hv,map_add]
  | monomial j a =>
    rw [row,Moment.functional_monomial,Moment.functional_monomial,coeff_smul]
    exact congrArg (a • ·) (slice_coeff ..)

theorem initial_weight (g : Three P Q R T f J p n) (H : K[X]) :
    At 3 (Moment.functional (forward T 66) H) (row T 3 H) := by
  have hz : X^3 ∣ Moment.functional (forward T 66) H := by
    induction H using Polynomial.induction_on' with
    | add U V hu hv => rw [map_add];exact dvd_add hu hv
    | monomial j a =>
      obtain ⟨D,hD,_⟩ := g.start j
      rw [Moment.functional_monomial,smul_eq_C_mul,hD]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨D,hD⟩ := hz
  refine ⟨D,hD,?_⟩
  rw [← series_coeff,hD,← coeff_zero_eq_eval_zero]
  exact (coeff_X_pow_mul D 3 0).symm

theorem shifted_weight (g : Three P Q R T f J p n) (h : Mother f F L W c)
    (H : K[X]) : At 4 (Moment.functional (forward T 66) (F*H)) (row T 4 (F*H)) := by
  obtain ⟨A,hA,he⟩ := g.initial_weight (F*H)
  have hz : row T 3 (F*H) = 0 := by simpa using g.full_denominator h (r:=0) (by decide) H
  obtain ⟨D,hD⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero A).trans (he.trans hz))
  rw [hD,← mul_assoc,← pow_succ] at hA
  refine ⟨D,hA,?_⟩
  rw [← series_coeff,hA,← coeff_zero_eq_eval_zero]
  exact (coeff_X_pow_mul D 4 0).symm

theorem square_moments (g : Three P Q R T f J 2 4) (h : Mother f F L W c) (ht : Thin P)
    (j : ℕ) (hj : j ≤ 3) : row T 4 (F^2*X^j) = 0 := by
  have hh : (augmented (forward T 66) 3 F (F*X^j)).det.coeff 13 = 0 := by
    apply augmented_zero (k:=3) (l:=6) _ h.three.le (natDegree_mul_le.trans ?_)
    · intro i hi k hk
      apply g.fourth ht
      simp [Fin.sum_univ_succ,added]
      omega
    rw [h.three,natDegree_X_pow]
    omega
  have hg (G : K[X]) : row T 3 (G*(F*X^j)) = 0 := by
    rw [mul_left_comm]
    simpa using g.full_denominator h (r:=0) (by decide) (G*X^j)
  have he := augmented_next 3 g.initial_weight (g.shifted_weight h) hg
  rw [← mul_assoc,← sq F,show 3+1+3*3 = 13 by decide,hh] at he
  exact (mul_eq_zero.mp he.symm).resolve_right g.lead

theorem affine (g : Three P Q R T f J 2 4) (h : Mother f F L W c) (ht : Thin P) :
    ∃ E : K[X], E.natDegree ≤ 1 ∧ ∀ z ∈ group f 8, (numer T F 1).eval z = E.eval z ∧
      (derivative (numer T F 1)).eval z = (derivative E).eval z := by
  let ν := (row T 4).comp (LinearMap.mul K K[X] (F^2))
  refine ⟨Moment.numerator ν (F^2),Moment.numerator_degree ν _ (s:=4) ?_ ?_,?_⟩
  · rw [natDegree_pow,h.three]
  · exact fun j hj => g.square_moments h ht j (by omega)
  intro z hz
  have hf : F.eval z = 0 := by rw [h.roots]; exact ClockReduction.sites_eval id hz
  have hv : numer T F 1 = F^2 * Moment.numerator (row T 4) (F^2) +
      Moment.numerator ν (F^2) := by
    rw [numer,show 1+3*1 = 2+2 by decide,pow_add,Moment.numerator_mul]
  simp [hv,derivative_mul,derivative_pow,hf]

end Three

end J2.ThreeEightyNine.Eights
