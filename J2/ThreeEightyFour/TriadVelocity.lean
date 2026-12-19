module

public import J2.ThreeEightyFour.TriadCyclic

/-! # Reading the first local translation from the two extreme coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

omit [IsAlgClosed K] in
theorem velocity (hz : z ≠ 0) (h : GD.Supported 3 3 A)
    (hd : A.natDegree ≤ 48) (hi : X^3 ∣ A) (ho : (X-C z)^15 ∣ A)
    (h' : GD.Supported 3 4 B) (hd' : B.natDegree ≤ 46) (hi' : X^4 ∣ B)
    (he : (X-C z)^15 ∣ B+derivative A*C u) :
    B.coeff 46 + 45*A.coeff 48*u*z = 0 := by
  let R := X^3-C (z^3)
  let H := X^2+C z*X+C (z^2)
  have hR : R = (X-C z)*H := by unfold R H; rw [map_pow,map_pow]; ring
  have hv : H.eval z ≠ 0 := by
    have : H.eval z = 3*z^2 := by simp [H]; ring
    rw [this]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  have ha := saturated h hd hi hz ho (by decide)
  let W := 3*C (A.coeff 48)*X^2*R + 45*C (A.coeff 48)*X^5
  have ht : derivative A = R^14*W := by
    conv_lhs => rw [ha]
    unfold W R
    simp only [derivative_mul,derivative_C,derivative_pow,derivative_sub,derivative_X]
    norm_num [map_ofNat]
    ring
  have hb : (X-C z)^14 ∣ B := by
    have hl := (pow_dvd_pow (X-C z) (by decide : 14 ≤ 15)).trans he
    rw [ht,hR,mul_pow,mul_assoc,mul_assoc] at hl
    exact (dvd_add_left (dvd_mul_right _ _)).mp hl
  have hh := saturated h' hd' hi' hz hb (by decide)
  have hu : (X-C z) ∣ H^14*(C (B.coeff 46)*X^4+W*C u) := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 14 (X_sub_C_ne_zero z))).mp
    convert he using 1
    · rw [← pow_succ]
    · conv_rhs => rw [hh,ht]
      rw [← mul_assoc,← mul_pow,← hR]
      unfold R
      ring
  have hj := dvd_iff_isRoot.mp hu
  rw [IsRoot.def,eval_mul,eval_pow] at hj
  have hh' := (mul_eq_zero.mp hj).resolve_left (pow_ne_zero _ hv)
  simp [W,R] at hh'
  apply mul_left_cancel₀ (pow_ne_zero 4 hz)
  linear_combination hh'

omit [CharZero K] [IsAlgClosed K] in
theorem original_entry (h : Bound (mixed 8 3) P 24)
    (he : 24+3*i = 8*j+k) :
    (coeffX (outer 24 P) k).coeff j = (slice P j).coeff i := by
  rw [coeffX_coeff,slice_coeff,entry,outer]
  conv_lhs => rw [P.as_sum,map_sum,MvPolynomial.coeff_sum]
  conv_rhs => rw [entry,P.as_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hu := h _ ht
  rw [wt_mixed] at hu
  rw [reindex_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial,
    wt_mixed]
  simp only [idx_eq_iff]
  have hx : ((↑(24:ℕ):ℤ) - (8*t 1-3*t 0)).toNat = k ∧ t 1 = j ↔ t = idx i j := by
    constructor
    · intro hv; exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
    · rintro rfl; rw [idx_left,idx_right]; omega
  simp only [hx]

omit [IsAlgClosed K] in
theorem Corner.velocity {p : Place K} (h : Corner P p) (hy : Bound (axis 1) P 48) :
    ((slice P 46).comp (X+C p.a)).coeff 115 +
    45*((slice P 48).comp (X+C p.a)).coeff 120*p.e*p.z = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := cover_row h.bound (hy.translateX_y p.a)
    (i := 3) (k := 0) (j := 48) (by decide) (by decide)
  obtain ⟨h₄,h₅,h₆⟩ := cover_row h.bound (hy.translateX_y p.a)
    (i := 4) (k := 1) (j := 46) (by decide) (by decide)
  obtain ⟨ha,hb⟩ := translated_orders p h.low
  rw [← slice_translateX,← slice_translateX,
    ← original_entry h.bound (k := 1) (by decide),← original_entry h.bound (k := 0) (by decide)]
  exact Triad.velocity h.zn h₁ h₂ h₃ ha h₄ h₅ h₆ hb

end J2.ThreeEightyFour.Triad
