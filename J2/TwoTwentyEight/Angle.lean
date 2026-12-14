module

public import J2.TwoTwentyEight.Variation
public import J2.TwoTwentyEight.Column
public import J2.GD.Jet.Residue

/-! # Detecting the fourth root coefficient on the stretched column -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {A B a b N R S f g l : Polynomial K} {u L k c : K}

theorem fourth [IsAlgClosed K] (h : EndForm 3 4 11 4 A B u L)
    (hu : u ≠ 0) (hL : L ≠ 0) : ¬ NoResidue A (X^4*B) := by
  rintro ⟨R,hr,hd⟩
  obtain ⟨f,g,hc,hf,hg⟩ := Eleven.corner_of_end h hu hL
  obtain ⟨l,hl⟩ := GD.jet_exists 1 5 (by decide : 0 < 3) hc.jet.base
  have hj := (hc.jet.lower (by decide : 5 ≤ 19)).quotient (p := 1) (j := 1) hl rfl
  simp only [pow_one] at hj
  have hn : B ≠ 0 := by intro he; have := h.db; rw [he,natDegree_zero] at this; omega
  have hb : (X^4*B).natDegree = 4+44 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow,h.db]
  rw [h.da] at hr
  apply hc.cube_nonzero hl (by decide : 4 < 5) (by decide)
  apply hf.residue_zero (hg.shift h.db.le 4) (pow_ne_zero 4 hu) h.da hb (by decide)
    rfl (by decide) (by decide) _ _ hd hj
  · apply (degree_lt_iff_coeff_zero _ _).mpr
    exact fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  exact coeff_eq_zero_of_natDegree_lt (by omega)

variable {P Q : Plane K} {m : ℕ} {J : K}

abbrev stretch (m : ℕ) (P : Plane K) := reindex (inward 1 4) (-(m:ℤ)) 1 P

omit [CharZero K] in
theorem next_row (hp : Bound (inward 1 4) P (-(m:ℤ))) (j : ℕ) :
    (coeffX (stretch m P) 1).coeff j = entry (zoom 1 4 P) (1+m) j := by
  rw [coeffX_coeff,zoom_eq hp,entry_pad]
  rfl

omit [CharZero K] in
theorem next_degree (hp : Bound (inward 1 4) P (-(m:ℤ))) :
    (coeffX (stretch m P) 1).natDegree ≤ m+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [next_row hp,← slice_coeff,slice_zoom]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)

omit [CharZero K] in
theorem next_jac (hp : Bound (inward 1 4) P (-33)) (hq : Bound (inward 1 4) Q (-44))
    (hj : localJac 9 12 P Q = MvPolynomial.C J*x K^19) :
    Eleven.Variation 6 (border (stretch 33 P)) (border (stretch 44 Q))
      (coeffX (stretch 33 P) 1) (coeffX (stretch 44 Q) 1) := by
  have he : localJac 3 4 (stretch 33 P) (stretch 44 Q) =
      x K^0*vertical (C (4*J)) := by
    have ht := inward_source hp hq hj
    norm_num at ht ⊢
    exact ht
  have hx := congrArg (fun U => coeffX U 1) he
  rw [coeffX_x_vertical] at hx
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hx
  unfold Eleven.Variation
  norm_num at hx ⊢
  linear_combination hx

omit [CharZero K] in
theorem next_moment (hp : Bound (inward 1 4) P (-33)) (hq : Bound (inward 1 4) Q (-44))
    (hv : Value P (y K^3*Q) 33 40 4 0) :
    AtIndex (stretch 33 P) (y K^3*stretch 44 Q) 33 2 1 0 := by
  have hy : Bound (inward 1 4) (y K) (-1) := bound_y K _
  have hr : reindex (inward 1 4) (-1) 1 (y K) = y K := by
    rw [show y K = MvPolynomial.monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term]
    simp [wt_inward,monomial_pair]
  have hx := hv.next (by decide) (by decide : 0 < 1) (by decide : 0 < 4) hp
    (n := 47) ((hy.pow 3).mul hq) (j := 1) rfl (M := 2) (by decide)
  change AtIndex (stretch 33 P)
    (reindex (inward 1 4) (↑(3:ℕ)*(-1)+ -44) 1 (y K^3*Q)) 33 2 1 0 at hx
  rw [(hy.pow 3).reindex_mul hq,hy.reindex_pow,hr] at hx
  exact hx

theorem next_zero [IsAlgClosed K] (hp : Bound (inward 1 4) P (-33))
    (hq : Bound (inward 1 4) Q (-44)) (hj : localJac 9 12 P Q = MvPolynomial.C J*x K^19)
    (hv : Value P (y K^3*Q) 33 40 4 0)
    (h : EndForm 3 4 11 4 (border (stretch 33 P)) (border (stretch 44 Q)) u L)
    (hu : u ≠ 0) (hL : L ≠ 0) : coeffX (stretch 33 P) 1 = 0 := by
  have ha : (border (stretch 33 P)).natDegree = 33 := h.da
  have he := h.eqn
  push_cast at he
  have hl : 1 < (border (stretch 33 P)).natDegree := by omega
  obtain ⟨k,c,hk,hc⟩ := variation_shape he (next_jac hp hq hj) hl
    (h.first 0 (by decide) (by decide)) (by rw [ha]; exact next_degree (m := 33) hp)
    (X_pow_dvd_iff.mpr (by
      intro j hj'
      rw [next_row (m := 33) hp]
      exact entry_zoom_zero _ (by decide : 0 < 4) (by interval_cases j <;> decide)))
    (by rw [next_row (m := 44) hq]; exact entry_zoom_zero _ (by decide : 0 < 4) (by decide))
  apply variation_zero he hL hl hk hc _ (fourth h hu hL)
  have hv' := (next_moment hp hq hv).differential (by decide) (by decide) ha
  have hy : coeffX (y K^3) 1 = 0 := by
    rw [show y K^3 = x K^0*vertical ((X:Polynomial K)^3) by rw [pow_zero,one_mul,map_pow,vertical_X],
      coeffX_x_vertical,ite_eq_right (by decide)]
  rwa [first_product,hy,zero_mul,add_zero,map_mul,map_pow,border_y] at hv'

theorem Full.stationary [IsAlgClosed K] {R : Plane K} {p : ℕ}
    (h : Full P Q R f J p) (cap : Bound (axis 0) P 9) (hf : f = X^11*g)
    (hg : g.eval 0 ≠ 0) : g.coeff 1 = 0 := by
  have hz := next_zero h.tie.first h.tie.second h.equation (h.third cap) (h.form hf) hg
    (mul_ne_zero (by norm_num) h.jn)
  have hp : (coeffX (stretch 33 P) 1).coeff 34 = 0 := by rw [hz,coeff_zero]
  rw [next_row (m := 33) h.tie.first,
    show 1+33 = 4*0+1*34 from rfl,entry_zoom _ (by decide : 0 < 4),
    entry,← border_coeff,h.first,hf,mul_pow,← pow_mul,coeff_X_pow_mul _ (11*3) 1] at hp
  have hh := congrArg (fun p => (p : Polynomial K).eval 0) (derivative_pow g 3)
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at hh
  simp [hp] at hh
  have h₁ := hh.resolve_left hg
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at h₁
  simpa using h₁

end J2.TwoTwentyEight
