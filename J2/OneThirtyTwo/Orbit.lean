module

public import J2.OneThirtyTwo.Terminal
public import J2.Poles.Sum

/-! # Sum of the three local contributions on a cubic orbit -/

@[expose] public section
noncomputable section
namespace J2.OneThirtyTwo
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q B W : Plane K}
  {z u v a b J t c : K} {k : ℕ} {g : Polynomial K}

omit [CharZero K] in
theorem first_term (ha : a ≠ 0) (hg : g.eval z ≠ 0)
    (h : border P = C a*((X-C z)*g)^k) :
    Starts (center z P) k ∧ (border (center z P)).coeff k = a*g.eval z^k := by
  classical
  have hgn : g ≠ 0 := by intro he; exact hg (by rw [he,eval_zero])
  have ht := mul_ne_zero (X_sub_C_ne_zero z) hgn
  have hn : border P ≠ 0 := h ▸ mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero k ht)
  constructor
  · refine ⟨by rw [border_center]; exact mt (comp_X_add_C_eq_zero_iff (t := z)).mp hn,?_⟩
    rw [border_center,← rootMultiplicity_eq_natTrailingDegree,h,
      rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero k ht)),
      rootMultiplicity_C,order_pow ht,rootMultiplicity_mul ht,rootMultiplicity_X_sub_C,
      ite_eq_left rfl,rootMultiplicity_eq_zero hg]
    simp
  · have hx := coeff_X_pow_mul ((g.comp (X+C z))^k) k 0
    rw [zero_add] at hx
    rw [border_center,h,mul_comp,C_comp,coeff_C_mul,pow_comp,mul_comp,sub_comp,X_comp,
      C_comp,add_sub_cancel_right,mul_pow,hx,coeff_zero_eq_eval_zero,eval_pow,eval_comp,
      eval_add,eval_X,eval_C,zero_add]

theorem contribution [IsAlgClosed K] (hu : u ≠ 0) (huv : u ≠ v)
    (ha : a ≠ 0) (hb : b ≠ 0) (hJ : J ≠ 0)
    (hp : border P = C a*(cluster u*cluster v)^3)
    (hq : border Q = C b*(cluster u*cluster v)^4)
    (hj : localJac 9 12 P Q = MvPolynomial.C J*x K^16)
    (hz : (cluster u).IsRoot z)
    (ht : Value (center z Q) (center z (x K^36*P^2)) 4 128 44 t) :
    t^2*(81*b^3*u^2*(u-v)^3) = a^3*J := by
  have hz' : z^3 = u := by simpa [cluster,IsRoot,sub_eq_zero] using hz
  have hn : z ≠ 0 := by intro he; rw [he] at hz'; exact hu (by rw [← hz']; norm_num)
  let g := (X^2+C z*X+C (z^2))*cluster v
  have hg : g.eval z = 3*z^2*(u-v) := by
    simp only [g,cluster,eval_mul,eval_add,eval_pow,eval_X,eval_C,eval_sub,hz']
    ring
  have hgn : g.eval z ≠ 0 := hg.trans_ne
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) (sub_ne_zero.mpr huv))
  have hf : cluster u*cluster v = (X-C z)*g := by
    unfold g
    rw [← mul_assoc]
    congr 1
    rw [cluster,← hz',map_pow,map_pow]
    ring
  rw [hf] at hp hq
  obtain ⟨p,h₃⟩ := first_term ha hgn hp
  obtain ⟨q,h₄⟩ := first_term hb hgn hq
  have he : localJac 9 12 (center z P) (center z Q) = MvPolynomial.C J*x K^16 := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  have hc : Chart (center z P) (center z Q) 3 4 3 5 1 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,p,q,J,hJ,he⟩
  rw [map_mul,map_pow,map_pow,show center z (x K) = x K from subst_x _ _] at ht
  have hs := terminal hc he ht
  rw [h₃,h₄] at hs
  have hcube : g.eval z^3 = 27*u^2*(u-v)^3 := by rw [hg,← hz']; ring
  apply mul_left_cancel₀ (pow_ne_zero 9 hgn)
  linear_combination hs - 3*t^2*b^3*g.eval z^9*hcube

omit [CharZero K] in
theorem three_squares {p q r : K} (hc : c ≠ 0)
    (hp : p^2*c = t) (hq : q^2*c = t) (hr : r^2*c = t) :
    ∃ j : K, (j = 1 ∨ j = 9) ∧ (p+(q+r))^2*c = j*t := by
  have he := eq_or_eq_neg_of_sq_eq_sq q p (mul_right_cancel₀ hc (hq.trans hp.symm))
  have hf := eq_or_eq_neg_of_sq_eq_sq r p (mul_right_cancel₀ hc (hr.trans hp.symm))
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl
  · exact ⟨9,Or.inr rfl,by linear_combination 9*hp⟩
  all_goals exact ⟨1,Or.inl rfl,by linear_combination hp⟩

theorem orbit [IsAlgClosed K] (hu : u ≠ 0) (huv : u ≠ v)
    (ha : a ≠ 0) (hb : b ≠ 0) (hJ : J ≠ 0)
    (hp : border P = C a*(cluster u*cluster v)^3)
    (hq : border Q = C b*(cluster u*cluster v)^4)
    (hj : localJac 9 12 P Q = MvPolynomial.C J*x K^16)
    (h : Piece Q (x K^36*P^2) B W 12 128) (hf : border B = cluster u^4) :
    ∃ j : K, (j = 1 ∨ j = 9) ∧
      entry W 44 11^2*(81*b^3*u^2*(u-v)^3) = j*(a^3*J) := by
  have hm : (cluster u).Monic := monic_X_pow_sub_C _ (by decide)
  have hd : (cluster u).natDegree = 3 := natDegree_X_pow_sub_C
  have hs : (cluster u).Separable := separable_X_pow_sub_C u (by norm_num) hu
  obtain ⟨l,hl,he,hw⟩ :=
    h.sum_roots (r := 4) (k := 3) hf hm hd hs (by decide) (by decide) (by decide : 44 < 128)
  obtain ⟨p,q,r,rfl⟩ := List.length_eq_three.mp hl
  have H (t : K) (ht : t ∈ [p,q,r]) : t^2*(81*b^3*u^2*(u-v)^3) = a^3*J := by
    obtain ⟨z,hz,hv⟩ := hw _ ht
    exact contribution hu huv ha hb hJ hp hq hj hz hv
  norm_num at he
  rw [he]
  have hn : 81*b^3*u^2*(u-v)^3 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb))
      (pow_ne_zero _ hu)) (pow_ne_zero _ (sub_ne_zero.mpr huv))
  exact three_squares hn (H p (by simp)) (H q (by simp)) (H r (by simp))

end J2.OneThirtyTwo
