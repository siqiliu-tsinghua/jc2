module

public import J2.Poles.Angle
public import J2.GD.Positive.Normalize

/-! # A nonzero leading residue at an unnormalized terminal double root -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue GD

variable {K : Type*} [Field K] [CharZero K] {A B R : Polynomial K} {J : K}
    {P Q : Plane K} {D c a d N : ℕ}

theorem Poles.double_nonzero (ha : A.natDegree = 4) (hb : B.natDegree = 6)
    (h₁ : ∀ j ≤ 4, ¬ 3 ∣ 4-j → A.coeff j = 0)
    (h₂ : ∀ j ≤ 6, ¬ 3 ∣ 6-j → B.coeff j = 0)
    (hj : 2*A*derivative B-3*derivative A*B = C J) (hn : J ≠ 0)
    (hr : R.degree < 4) (hd : A ∣ B-R) : R.coeff 3 ≠ 0 := by
  have hA : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; contradiction
  have hB : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; contradiction
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  have h₃ : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hA)
  have h₄ : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hB)
  have hf : EndForm 2 3 2 3 (unitLeading A) (unitLeading B) 1 (J*a*b) := by
    refine ⟨(unit_degree hA).trans ha,(unit_degree hB).trans hb,?_,?_,?_,?_,?_⟩
    · simpa only [one_pow,unit_degree hA,ha] using (unit_monic hA).coeff_natDegree
    · simpa only [one_pow,unit_degree hB,hb] using (unit_monic hB).coeff_natDegree
    · intro j hj h
      rw [unitLeading,coeff_mul_C,h₁ j hj h,zero_mul]
    · intro j hj h
      rw [unitLeading,coeff_mul_C,h₂ j hj h,zero_mul]
    change 2*(A*C a)*derivative (B*C b)-3*derivative (A*C a)*(B*C b) = _
    rw [derivative_mul,derivative_mul,derivative_C,derivative_C,map_mul,map_mul]
    linear_combination C a*C b*hj
  intro hz
  have hdiv : unitLeading A ∣ unitLeading B - R*C b := by
    obtain ⟨T,hT⟩ := hd
    have hu : C a*C a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ h₃,map_one]
    refine ⟨C a⁻¹*T*C b,?_⟩
    change B*C b - R*C b = A*C a*(C a⁻¹*T*C b)
    linear_combination C b*hT - A*T*C b*hu
  have he := hf.double (v := 0) one_ne_zero (by rwa [degree_mul_C h₄])
    (by rw [coeff_mul_C,hz,zero_mul,zero_mul]) hdiv
  simp [hn,h₃,h₄] at he

theorem Tie.double_terminal (h : Chart P Q 2 3 D c 2) (t : Tie P Q 2 3 2 a 3)
    (hd : 3*D = a*2+d) (hn : 0 < d) (he : 3*(5*D-c)+a = a*10)
    (hv : Value P Q 4 N a 0) (hN : 10*a+1 ≤ 3*N) : False := by
  have ha : (initialCol P a 3 4).natDegree = 4 := h.first.column_degree t.ap t.bp t.first
  have hb : (initialCol Q a 3 6).natDegree = 6 := h.second.column_degree t.ap t.bp t.second
  obtain ⟨J,hJ,hj⟩ := h.equation
  have hx := t.end_eqn hj hd hn he
  obtain ⟨R,hr,he',hdiv⟩ := hv.leading (by decide) t.ap t.bp t.first t.second
    (by omega) (by omega) ha
  exact Poles.double_nonzero ha hb (fun _ => t.first.initial_gap t.coprime)
    (fun _ => t.second.initial_gap t.coprime) (by simpa using hx)
    (div_ne_zero (mul_ne_zero (by norm_num : (3:K) ≠ 0) hJ) (Nat.cast_ne_zero.mpr hn.ne'))
    hr hdiv (he'.trans (zero_mul _))

end J2
