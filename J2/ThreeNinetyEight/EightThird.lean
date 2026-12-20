module

public import J2.ThreeNinetyEight.EightCancel
public import J2.ThreeNinetyEight.EightDepth

/-! # The third leading minor at the three eightfold points -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.Extra
open Polynomial Residue Poles Minors Octuple RationalMinors ExtraOctuple Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R B : Plane K} {f g A : K[X]} {J z w u : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}

open scoped Classical

variable {v : K → K}

omit [CharZero K] [IsAlgClosed K] in
theorem second_sum (ht : (group f 8).card = 3) (hv : ∀ i ∈ group f 8, v i ≠ 0)
    (h₀ : ∑ i ∈ group f 8, v i = 0) (h₁ : ∑ i ∈ group f 8, i*v i = 0) :
    ∑ i ∈ group f 8, i^2*v i ≠ 0 := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp ht
  have ha := hv a (by rw [he]; simp)
  intro h₂
  simp [he,hab,hac,hbc] at h₀ h₁ h₂
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)) ha
  linear_combination h₂ - (b+c)*h₁ + b*c*h₀

theorem Input.third (t : Input P Q f J) (h0 : f.rootMultiplicity 0 = 1)
    (low : ∀ x, f.rootMultiplicity x ≤ 1 ∨ f.rootMultiplicity x = 8)
    (ht : (group f 8).card = 3)
    (g : Minors.Table (left P) (right Q) B 66 30 2 M)
    (he : border B = border (left P)) :
    X^9 ∣ (principal M 3).det ∧ (principal M 3).det.coeff 9 ≠ 0 := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (group f 8).card by omega)
  obtain ⟨v,hv⟩ := signals t.face
  have hs := fun i hi => (hv i hi).2.1
  obtain ⟨h₀,h₁⟩ := t.cancel h0 low (v := v) hs ((mem_group (by decide : 0 < 8)).mp hx)
  have h₂ := second_sum ht (fun i hi => (hv i hi).1) h₀ h₁
  let D := Matrix.of fun r s : Fin 3 => ∑ i ∈ group f 8, i^(r.val+s.val)*v i
  have hd : D.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    norm_num [D,h₀,h₁]
    exact h₂
  have hdet := At.det (r := fun _ : Fin 3 => 3) (s := fun _ => 0)
    (A := principal M 3) (G := D)
    fun r s => t.leading h0 low hs g he (i := r.val+s.val) (by omega)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_zero,add_zero]
    at hdet
  refine ⟨?_,hdet.coeff.trans_ne hd⟩
  obtain ⟨L,hL,_⟩ := hdet
  exact ⟨L,hL⟩

theorem Input.three (t : Input P Q f J) (h0 : f.rootMultiplicity 0 = 1)
    (low : ∀ x, f.rootMultiplicity x ≤ 1 ∨ f.rootMultiplicity x = 8)
    (ht' : (group f 8).card = 3) : False := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (group f 8).card by omega)
  obtain ⟨A,M,ha,ht⟩ := RationalMinors.rows (m := 66) (Q := Q) t.first (by decide) t.top 2
  have hd := mul_ne_zero ha t.top
  obtain ⟨hn,ho⟩ := ht.origin (b := 3) (r := 6) (s := 9) t.first (by decide)
    t.upper t.upper' t.unit hd (h := 3) (l := 9) (n := 30) le_rfl
    (fun g e => t.third h0 low ht' g e)
  have he : 3*(A*slice P 66).natDegree ≤ (principal M 3).det.natDegree+27 := by
    apply RationalMinors.single hd hn
    · norm_num at ho ⊢; omega
    intro v hv
    have hm := t.light hv
    have hf := ht.finite (h := 3) t.keller t.first hd le_rfl hn (hm.trans_lt (by decide))
    norm_num at hf ⊢; omega
  obtain ⟨c,hc,hc'⟩ := t.origin
  have hv : (slice (atInfinity 264 P) 66).eval 0 ≠ 0 := by
    rw [slice_border,hc',coeff_C_mul,coeff_X_pow_self,mul_one]
    exact hc
  obtain ⟨B,L,i,hL,hb,hi,hle⟩ := ht.reverse (h := 3) t.first (by decide) t.infinity t.infinity' hv
    hd le_rfl hn he 5000
  change border (atInfinity 264 P) = C ((slice (atInfinity 264 P) 66).eval 0)*border B at hb
  rw [slice_border,hc',coeff_C_mul,coeff_X_pow_self,mul_one] at hb
  have heq : border B = X^66 := (mul_left_cancel₀ (C_ne_zero.mpr hc) hb).symm
  obtain ⟨a,_,hj⟩ := t.reverse
  apply t.irregular ((mem_group (by decide : 0 < 8)).mp hx) low
  norm_num at hle
  exact regular_three hL heq (t.mirror h0) hj (by omega) hi (by omega)

end J2.ThreeNinetyEight.Extra
