module

public import J2.Poles.TripleCube
public import J2.GD.Jet.Residue
public import J2.GD.Jet.Quadratic

/-! # The cube quotient at a triple terminal point of type 3 to 4 -/

@[expose] public section
noncomputable section
namespace J2.GD.Triple34
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {A B R f g : Polynomial K} {a b L : K}

/-- The seventh coefficient is read beyond the initial GD agreement of length five. -/
def quotient (a b : K) : Polynomial K :=
  C 1*X^0 + C (3*a)*X^1 + C (3*(a^2+b))*X^2 + C (a*(a^2+6*b))*X^3 +
  C ((-5*a^4+279*a^2*b+189*b^2)/81)*X^4 +
  C (a*(-17*a^4+120*a^2*b+567*b^2)/243)*X^5 +
  C ((a^6-225*a^4*b+1620*a^2*b^2+81*b^3)/2187)*X^6 +
  C (a^3*(13*a^4-162*a^2*b+540*b^2)/6561)*X^7

set_option maxHeartbeats 1200000 in
theorem expansion (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 3)
    (h₀ : f.coeff 0 = 1) (h₁ : f.coeff 1 = a) (h₂ : f.coeff 2 = b)
    (g₀ : g.coeff 0 = 1) (g₁ : g.coeff 1 = 4*a/3) (g₂ : g.coeff 2 = 2*a^2/9+4*b/3)
    (g₃ : g.coeff 3 = 4*a*b/9-4*a^3/81) :
    Agree 8 (g^3) (f*quotient a b) := by
  have fz (i : ℕ) (hi : 2 < i) : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi)
  have gz (i : ℕ) (hi : 3 < i) : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)
  apply Agree.of_coeff
  intro i hi
  rw [pow_succ,sq]
  interval_cases i <;>
    norm_num [coeff_product,Finset.sum_range_succ,h₀,h₁,h₂,g₀,g₁,g₂,g₃,fz,gz] <;>
    simp only [quotient,coeff_add,coeff_C_mul_X_pow] <;> norm_num <;> ring

theorem seventh (ha : a ≠ 0) (h : 5*a^4-36*a^2*b+54*b^2 = 0) :
    (quotient a b).coeff 7 ≠ 0 := by
  intro hz
  simp only [quotient,coeff_add,coeff_C_mul_X_pow] at hz
  norm_num at hz
  have hv : 13*a^4-162*a^2*b+540*b^2 = 0 := hz.resolve_left ha
  have he : 37*a^2 = 198*b := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linear_combination 10*h-hv
  apply pow_ne_zero 4 ha
  linear_combination 726/115*h + (198*b-95*a^2)/115*he

theorem compute (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 3)
    (h₀ : f.coeff 0 = 1) (g₀ : g.coeff 0 = 1)
    (hL : L ≠ 0) (ht : theta 4 3 f g = C L*X^5) :
    ∃ l, Agree 8 (g^3) (f*l) ∧ l.coeff 7 ≠ 0 := by
  let a := f.coeff 1
  let b := f.coeff 2
  have fz (i : ℕ) (hi : 2 < i) : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi)
  have gz (i : ℕ) (hi : 3 < i) : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)
  have H (i : ℕ) := (theta_recurrence 4 3 g (show f.eval 0 = 1 by
    rw [← coeff_zero_eq_eval_zero,h₀]) i).symm.trans (congrArg (fun p => coeff p i) ht)
  have H₁ := H 1
  have H₂ := H 2
  have H₃ := H 3
  have H₄ := H 4
  have H₅ := H 5
  norm_num [Finset.sum_range_succ,coeff_C_mul_X_pow,show f.coeff 1 = a from rfl,
    show f.coeff 2 = b from rfl,g₀,fz,gz] at H₁ H₂ H₃ H₄ H₅
  have g₁ : g.coeff 1 = 4*a/3 := by linear_combination -H₁/3
  rw [g₁] at H₂ H₃
  have g₂ : g.coeff 2 = 2*a^2/9+4*b/3 := by linear_combination -H₂/6
  rw [g₂] at H₃ H₄
  have g₃ : g.coeff 3 = 4*a*b/9-4*a^3/81 := by linear_combination -H₃/9
  rw [g₃] at H₄ H₅
  have ha : a ≠ 0 := by
    intro hn
    simp [hn,hL.symm] at H₅
  refine ⟨_,expansion hf hg h₀ rfl rfl g₀ g₁ g₂ g₃,seventh ha ?_⟩
  linear_combination 81*H₄/4

theorem nonzero (hd : A.natDegree = 9) (he : B.natDegree = 12)
    (ha : ∀ i ≤ 9, ¬4 ∣ 9-i → A.coeff i = 0)
    (hb : ∀ i ≤ 12, ¬4 ∣ 12-i → B.coeff i = 0)
    (hL : L ≠ 0) (h : 3*A*derivative B-4*derivative A*B = C L)
    (hr : R.degree < 9) (hz : R.coeff 8 = 0) (hv : A ∣ B^3-R) : False := by
  have hx : A.coeff 9 ≠ 0 := by
    rw [← hd,coeff_natDegree,leadingCoeff_ne_zero]
    intro h; rw [h,natDegree_zero] at hd; contradiction
  have hy : B.coeff 12 ≠ 0 := by
    rw [← he,coeff_natDegree,leadingCoeff_ne_zero]
    intro h; rw [h,natDegree_zero] at he; contradiction
  obtain ⟨f,hf⟩ := reflected (by decide : 0 < 4) hd.le hx rfl ha
  obtain ⟨g,hg⟩ := reflected (by decide : 0 < 4) he.le hy rfl hb
  have ht := hf.bracket hg hx hy (by decide) hd.le he.le
    (m := 4) (n := 3) rfl (s := 5) rfl (by simpa using h)
  obtain ⟨l,hl,hn⟩ := compute (by have := hf.low; omega) (by have := hg.low; omega)
    hf.base hg.base (div_ne_zero hL (by simp [hx,hy])) ht
  exact hn (hf.residue_zero (hg.pow he.le 3) (pow_ne_zero _ hy) hd
    (by rw [natDegree_pow,he]) (by decide) (d := 7) rfl (by decide) (by decide) hr hz hv hl)

theorem exclude [IsAlgClosed K] {P Q : Plane K} (h : Chart P Q 3 4 10 5 3)
    (hv : Value P (Q^3) 9 256 91 0) : False := by
  obtain ⟨U,V,path,g,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 13 4) rfl
  have hw := hv.power_shifts (by decide) path
  have ha := g.first.column_degree t.ap t.bp t.first
  have hb := g.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hr,hs,ht⟩ := hw.power_leading (by decide) t.ap t.bp t.first t.second
    rfl (by decide) ha
  obtain ⟨J,hJ,hj⟩ := g.equation
  have hx := t.end_eqn hj (d := 1) rfl (by decide) rfl
  exact nonzero ha hb (fun _ => t.first.initial_gap t.coprime)
    (fun _ => t.second.initial_gap t.coprime) (L := 4*J) (by simp [hJ])
    (by simpa [initialCol] using hx) hr (hs.trans (zero_mul _)) ht

end J2.GD.Triple34
