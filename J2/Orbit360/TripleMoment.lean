module

public import J2.Orbit360.Visible
public import J2.TwoTen.Triple

/-! # A test multiplier at the triple point on the 13/5 angle -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


namespace FourTwoFive
variable [CharZero K]

open GD in
theorem blocked
    (ha : A.natDegree = 2*3) (hb : B.natDegree = 5*3)
    (h₁ : ∀ j ≤ 2*3, ¬ 5 ∣ 2*3-j → A.coeff j = 0)
    (h₂ : ∀ j ≤ 5*3, ¬ 5 ∣ 5*3-j → B.coeff j = 0)
    (hj : 2*A*derivative B-5*derivative A*B = C J) (hn : J ≠ 0)
    (hr : T.degree < ↑(2*3:ℕ)) (he : T.coeff (2*3-1) = 0)
    (hd : A ∣ B-T) : False := by
  have hA : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; omega
  have hB : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; omega
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  have h₃ : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hA)
  have h₄ : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hB)
  have hf : EndForm 2 5 3 5 (unitLeading A) (unitLeading B) 1 (J*a*b) := by
    refine ⟨(unit_degree hA).trans ha,(unit_degree hB).trans hb,?_,?_,?_,?_,?_⟩
    · simpa only [one_pow,unit_degree hA,ha] using (unit_monic hA).coeff_natDegree
    · simpa only [one_pow,unit_degree hB,hb] using (unit_monic hB).coeff_natDegree
    · intro j hj h
      rw [unitLeading,coeff_mul_C,h₁ j hj h,zero_mul]
    · intro j hj h
      rw [unitLeading,coeff_mul_C,h₂ j hj h,zero_mul]
    change 2*(A*C a)*derivative (B*C b)-5*derivative (A*C a)*(B*C b) = _
    rw [derivative_mul,derivative_mul,derivative_C,derivative_C,map_mul,map_mul]
    linear_combination C a*C b*hj
  apply TwoTen.Triple.nonzero hf one_ne_zero (by simp [hn,h₃,h₄])
    (T := T*C b) (by rwa [degree_mul_C h₄]) (v := 0)
    (by rw [coeff_mul_C,he,zero_mul,zero_mul]) ?_ rfl
  obtain ⟨W,hW⟩ := hd
  have hu : C a*C a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ h₃,map_one]
  refine ⟨C a⁻¹*W*C b,?_⟩
  change B*C b - T*C b = A*C a*(C a⁻¹*W*C b)
  linear_combination C b*hW - A*W*C b*hu

variable [IsAlgClosed K]

theorem read (h : Chart (center z P) (center z Q) 2 5 8 4 3)
    (hv : Value (center z P) (center z (G*Q)) 6 128 26 v) :
    v = 0 ↔ (border G).eval z = 0 := by
  obtain ⟨U,V,path,g,t⟩ := h.forced (a := 13) (b := 5)
    (by decide +kernel) (by decide) (by decide)
  have ha := g.first.column_degree t.ap t.bp t.first
  have hb := g.second.column_degree t.ap t.bp t.second
  rw [map_mul,← pow_one (center z Q)] at hv
  obtain ⟨R,hr,hr',hdiv⟩ := DoubleSix.read hv (by decide) path t.ap t.bp t.first t.second
    (by decide) (by decide) ha
  rw [pow_one,border_center,eval_comp,eval_add,eval_X,eval_C,zero_add] at hdiv
  refine ⟨?_,DoubleSix.mute (m := 6) ha (by decide) hr hr' hdiv⟩
  intro hv
  rw [hv,zero_mul] at hr'
  by_contra hg
  obtain ⟨W,hW,hW',hW''⟩ := DoubleSix.divide hr hr' hdiv hg
  obtain ⟨J,hJ,hj⟩ := g.equation
  have hj' := t.end_eqn hj (d := 1) (by decide) (by decide) (by decide)
  refine blocked ha hb (fun _ => t.first.initial_gap t.coprime)
    (fun _ => t.second.initial_gap t.coprime) (J := 5*J)
    (by simpa [initialCol] using hj') (by simp [hJ]) hW hW' hW''

end FourTwoFive

end J2.Orbit360
