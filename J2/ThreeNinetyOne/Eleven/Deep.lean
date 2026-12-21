module

public import J2.ThreeNinetyOne.Eleven.Finite
public import J2.ThreeNinetyOne.Eleven.Highest
import Mathlib.Algebra.CharZero.Infinite

/-! # Transporting the light root through quadratic inversion -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open MvPolynomial Residue Five357 TwoTen.Ten

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z : K} {r E : ℕ} {V W : Plane K} {t : Polynomial K} {n : ℕ}

theorem pull_dvd (h : Pull E δ P A) (p : Box P E r δ)
    (hd : Light E P t)
    (hi : x K^E ∣ 1-(V*(V-C δ*x K))*W)
    (ht : x K^6 ∣ V*W-Polynomial.aeval (x K*W) t) :
    x K^E ∣ subst (x K) V A := by
  let e := (reduceX K E).comp (subst (x K) V)
  let w := (reduceX K E).comp (subst (x K*W) (V*W))
  let q := e (quad δ)
  have hu : q * reduceX K E W = 1 := by
    rw [← reduce_eq,map_one] at hi
    simpa only [q,e,AlgHom.comp_apply,quad,map_mul,map_sub,subst_x,subst_y,subst_C]
      using hi.symm
  have hx : e (x K) = q*w (x K) := by
    simp only [e,w,AlgHom.comp_apply,subst_x,map_mul]
    linear_combination -(reduceX K E (x K))*hu
  have hy : e (y K) = q*w (y K) := by
    simp only [e,w,AlgHom.comp_apply,subst_y,map_mul]
    linear_combination -(reduceX K E V)*hu
  have hv := evaluate h p.degree e w rfl (.of_mul_eq_one _ hu) hx hy
  have hh := J2.Light.Deep.subst_dvd hd (dvd_mul_right (x K) W) ht
  rw [subst_subst,map_add,subst_y,J2.Light.subst_along_arc,sub_add_cancel,subst_x] at hh
  have hz : w P = 0 := reduce_zero.mpr hh
  rw [hz,mul_zero] at hv
  exact reduce_zero.mp hv

theorem deep_of_dvd (h : x K^n ∣ zoom 6 1 P) :
    Bound (inward 6 1) P (-↑n) := by
  intro d hd
  rw [wt_inward]
  have hi : n ≤ 1*d 0+6*d 1 := by
    by_contra! hl
    have he := entry_zoom 6 (by decide : 0 < 1) P (d 0) (d 1)
    rw [← coeffX_coeff,coeffX_vanish h hl,Polynomial.coeff_zero,entry,idx_eta] at he
    exact MvPolynomial.mem_support_iff.mp hd he.symm
  omega

theorem pull_light (h : Pull E δ P A) (p : Box P E r δ)
    (hd : Light E P t) (u : Polynomial K)
    (hi : let V := along u+x K^6*y K
          x K^E ∣ 1-(V*(V-C δ*x K))*W ∧
            x K^6 ∣ V*W-Polynomial.aeval (x K*W) t) (z : K) :
    Light E (move z A) (u-Polynomial.C z*Polynomial.X) := by
  apply deep_of_dvd
  have hv := pull_dvd h p hd hi.1 hi.2
  simp only [move,zoom,pow_one,subst_subst,subst_x,shiftY,map_add,subst_y,map_mul,
    subst_C,J2.Light.subst_along_arc]
  simp only [← show along (u-Polynomial.C z*Polynomial.X) =
    Polynomial.aeval (x K) (u-Polynomial.C z*Polynomial.X) from rfl,map_sub,map_mul,
    along_C,along_X]
  convert hv using 3
  ring

structure Model4 (A B : Plane K) (β z J : K) : Prop where
  nz : β ≠ 0
  jn : J ≠ 0
  equation : localJac 24 30 A B = C J*x K^49*(y K^2-C z*x K^2)^4
  p : Bound (dir 0 1) A 4
  q : Bound (dir 0 1) B 5
  left : Bound (dir 1 1) A 26
  right : Bound (dir 1 1) B 32
  high : ∃ r, Bound (dir 1 1) (A-C r*x K^22*(y K^2-C z*x K^2)^2) 25
  first : border A = (1+Polynomial.C β*Polynomial.X)^4
  second : border B = (1+Polynomial.C β*Polynomial.X)^5
  light : ∃ u, Light 24 A u ∧ Light 30 B u

theorem Input.model4_at [CharZero K] (h : Input P Q R β J)
    (p : Box P 24 4 δ) (q : Box Q 30 5 δ) (h₁ : Light 24 P t) (h₂ : Light 30 Q t)
    {u s : Polynomial K}
    (hs : Polynomial.X^6 ∣ 1-u*(u-Polynomial.C δ*Polynomial.X)*s)
    (ht : Polynomial.X^6 ∣ u*s-t.comp (Polynomial.X*s)) :
    ∃ A B, Model4 A B β ((δ/2)^2) (-J) ∧ Light 24 A (u-Polynomial.C (δ/2)*Polynomial.X) := by
  obtain ⟨A,hp⟩ := pull p
  obtain ⟨B,hq⟩ := pull q
  obtain ⟨ha,ha'⟩ := move_size hp p (by decide) (δ/2)
  obtain ⟨hb,hb'⟩ := move_size hq q (by decide) (δ/2)
  obtain ⟨W,h₃,h₄⟩ := lift_arc_pair hs ht 30
  have hl := pull_light hp p h₁ u (W:=W) ⟨(pow_dvd_pow _ (by decide : 24 ≤ 30)).trans h₃,h₄⟩ (δ/2)
  refine ⟨_,_,⟨h.nz,neg_ne_zero.mpr h.data.jn,
    move_equation (pull_equation p q hp hq h.data.equation),ha,hb,
    ha'.mono (by decide),hb'.mono (by decide),⟨_,pull_high hp p⟩,?_,?_,⟨_,hl,pull_light hq q h₂ u (W:=W) ⟨h₃,h₄⟩ _⟩⟩,hl⟩
  · simpa [move,border_subst,shiftY] using pull_border hp p h.data.first
  · simpa [move,border_subst,shiftY] using pull_border hq q h.data.second

theorem Input.model4 [CharZero K] (h : Input P Q R β J)
    (p : Box P 24 4 δ) (q : Box Q 30 5 δ) :
    ∃ A B, Model4 A B β ((δ/2)^2) (-J) := by
  obtain ⟨t,ht,h₁,h₂⟩ := h.light
  have ht' : t.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,ht]; exact neg_ne_zero.mpr h.nz
  obtain ⟨u,s,h₃,h₄⟩ := arc_pair ht' δ
  obtain ⟨A,B,hm,_⟩ := h.model4_at p q h₁ h₂ h₃ h₄
  exact ⟨A,B,hm⟩

end J2.ThreeNinetyOne.Eleven
