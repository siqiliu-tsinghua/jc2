module

public import J2.TwoForty.Triple.Clear

/-! # Recovering the three zeros of a low-degree remainder from the local charts -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue Moment

variable {K : Type*} [Field K] {P Q R S G D H : Plane K} {a z J c d e α β : K}
    {f : Polynomial K} {i : ℕ}

/-- The cubic has a simple leading root in this chart and the first
polynomial part vanishes to order at least 23. -/
def Contact (G R : Plane K) (a : K) : Prop :=
  ∃ (φ : Plane K →ₐ[K] Plane K) (u : K) (L : Plane K), u ≠ 0 ∧ φ (x K) = C u*x K^2 ∧
    (∀ A, (border (φ A)).eval 0 = (border A).eval a) ∧
    φ G = x K^7*L ∧ border L ≠ 0 ∧ (border L).eval 0 = 0 ∧ x K^23 ∣ φ R

theorem view_at (z α β : K) (A : Plane K) :
    (border (view z α β A)).eval 0 = (border A).eval 0 := by
  induction A using MvPolynomial.induction_on with
  | C t => rw [view_C]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P i ih =>
    rw [map_mul,map_mul,map_mul,Polynomial.eval_mul,ih,Polynomial.eval_mul]
    fin_cases i
    · change _ * (border (view _ _ _ (x K))).eval _ = _ * (border (x K)).eval _
      simp
    change _ * (border (view _ _ _ (y K))).eval _ = _ * (border (y K)).eval _
    simp

theorem Point.contact (h : Point (center a P) (center a Q) J f z α β)
    (hf : Fractions P Q G R S c d e) (hg : Fits (center a G) z α β) :
    Contact G R a := by
  obtain ⟨t,ht,L,hw,hl⟩ := hg.lead
  obtain ⟨U,_,hu,_⟩ := h.parts (hf.centered a) hw ht hl
  refine ⟨(view z α β).comp (center a),1,L,one_ne_zero,?_,?_,hw,?_,?_,U,hu⟩
  · rw [AlgHom.comp_apply,show center a (x K) = x K by simp [center],view_x,map_one,one_mul]
  · intro A
    rw [AlgHom.comp_apply,view_at,border_center,Polynomial.eval_comp]
    simp
  · rw [hl];exact mul_ne_zero (Polynomial.C_ne_zero.mpr ht) Polynomial.X_ne_zero
  rw [hl];simp

theorem Contact.opposite (h : Contact G R a) (hg : mirror G = -G)
    (hr : mirror R = R) : Contact G R (-a) := by
  obtain ⟨φ,u,L,hu,hx,he,hG,hl,h₀,hR⟩ := h
  refine ⟨φ.comp mirror,-u,-L,neg_ne_zero.mpr hu,?_,?_,?_,?_,?_,?_⟩
  · rw [AlgHom.comp_apply,show mirror (x K) = -x K by simp [mirror],map_neg,hx,map_neg,neg_mul]
  · intro A
    rw [AlgHom.comp_apply,he,mirror_border,Polynomial.eval_comp]
    simp
  · rw [AlgHom.comp_apply,hg,map_neg,hG,mul_neg]
  · rwa [map_neg,neg_ne_zero]
  · simp [h₀]
  rwa [AlgHom.comp_apply,hr]

theorem Contact.vanish (h : Contact G R a) (hd : R = G*H+x K^i*D)
    (hi : i < 12) : (border D).eval a = 0 := by
  obtain ⟨φ,u,L,hu,hx,he,hG,hl,h₀,hR⟩ := h
  rw [hd,map_add,map_mul,map_mul,map_pow,hx,hG,mul_pow,← pow_mul,
    mul_comm (C u^i),mul_assoc (x K^(2*i)),mul_comm (x K^7),mul_assoc L] at hR
  have hv : x K^(2*i) ∣ x K^7*φ H := by
    apply x_pow_cancel hl
    exact (dvd_add_left (dvd_mul_right _ _)).mp ((pow_dvd_pow _ (by omega : 2*i ≤ 23)).trans hR)
  obtain ⟨V,hv⟩ := hv
  rw [hv,mul_left_comm L,← mul_add] at hR
  obtain ⟨U,hw⟩ := (pow_dvd_pow _ (by omega : 2*i+1 ≤ 23)).trans hR
  rw [pow_succ,mul_assoc] at hw
  have hb := congrArg (fun A : Plane K => (border A).eval 0)
    (mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero 0 : x K ≠ 0)) hw)
  simp [he,h₀,hu] at hb
  exact hb

theorem Frame.mirror_first (h : Frame P Q a J f) (t : Test G a)
    (hf : Fractions P Q G R S c d e) : mirror R = R := by
  have hl := hf.linear
  have hh := map_dvd mirror hl
  rw [map_pow,show mirror (x K) = -x K by simp [mirror],(show Even 24 by decide).neg_pow,
    map_sub,map_mul,map_mul,h.even_q,h.even_p,t.odd.odd (by decide),map_add,map_mul,
    t.odd.odd (by decide),map_mul,show mirror (C c) = C c by simp [mirror],map_pow,
    show mirror (x K) = -x K by simp [mirror],(show Odd 15 by decide).neg_pow] at hh
  have hr : x K^24 ∣ mirror R-R := by
    apply x_pow_cancel (t.first.trans_ne (base_monic a).ne_zero)
    apply x_pow_cancel h.monicY.border_ne
    convert dvd_add hl hh using 1
    ring
  have hb : Bound ordinary (mirror R) 12 :=
    hf.first.subst (by simpa using (bound_x K ordinary).C_mul (-1))
      (by simpa using (bound_y K ordinary).C_mul (-1))
  exact (axis_left hb).equal_of_dvd (axis_left hf.first) (by decide) hr

open Polynomial in
theorem three_zeros [CharZero K] (ha : a ≠ 0) (hd : f.natDegree ≤ 2) (h₀ : f.eval 0 = 0)
    (h₁ : f.eval a = 0) (h₂ : f.eval (-a) = 0) : f = 0 := by
  have hc := coprime_linear (z := (0:K)) (v := (Polynomial.X-Polynomial.C a)*(Polynomial.X-Polynomial.C (-a))) (by simp [ha])
  have ht := coprime_linear (z := a) (v := Polynomial.X-Polynomial.C (-a)) (by simp [ha])
  have he : base a ∣ f := by
    rw [base,mul_assoc]
    rw [map_zero,sub_zero] at hc
    exact hc.mul_dvd (X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans h₀))
      (ht.mul_dvd (dvd_iff_isRoot.mpr h₁) (dvd_iff_isRoot.mpr h₂))
  by_contra hn
  have hw := natDegree_le_of_dvd he hn
  rw [base_degree] at hw
  omega

theorem Test.reduce [CharZero K] (t : Test G a) (ha : a ≠ 0) (hb : Bound ordinary R 12)
    (h₀ : Contact G R 0) (h₁ : Contact G R a) (h₂ : Contact G R (-a)) :
    ∃ H r, R = G*H+C r*x K^12 := by
  have hm : MonicY G 3 := Cover.monic t.bound (base_monic a) (base_degree a) t.first
  obtain ⟨D,hD⟩ := table hm (by decide) (by decide : 0 < 1)
    (Cover.diag t.bound) (Cover.diag (m := 12) hb)
  obtain ⟨H,_,he⟩ := hD.div
  have hh (i : ℕ) (hi : i ≤ 12) : x K^i ∣ D := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨U,rfl⟩ := ih (by omega)
      have hl : Bound (axis 1) U (↑(2:ℕ)) := low_of_pad hD.low
      have hd := hl.horizontal_degree 0
      rw [coeffX_zero] at hd
      have hz := three_zeros ha hd (h₀.vanish he hi) (h₁.vanish he hi) (h₂.vanish he hi)
      rw [pow_succ]
      exact mul_dvd_mul_left _ (x_dvd hz)
  have hd : Bound ordinary D 12 := by
    have hu := hD.numerator
    rw [show dir 1 (↑(1:ℕ)) = ordinary by funext i; simp [dir,ordinary]] at hu
    simpa using hu
  obtain ⟨r,hr⟩ := terminal_term hd (hh 12 le_rfl)
  exact ⟨H,r,by rwa [hr] at he⟩

end J2.TwoForty.First
