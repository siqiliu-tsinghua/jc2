module

public import J2.DoubleRim.Read

/-! # Comparison of the two terminal values on the quadratic -/

@[expose] public section
noncomputable section
namespace J2.DoubleRim
open Polynomial

variable {K : Type*} [Field K] {P Q R S H T : Plane K}
    {a b c d e t l u v w z p q r J : K} {m n i j k : ℕ} {f g : K[X]}
open FourClusters (atCurve atCurve_x atCurve_y atCurve_C at_zero)
open GD (Agree)
open Residue

/-- Only the two indicated orders at the positive end are used. -/
def Sample (P Q : Plane K) (z u p : K) : Prop :=
  ∀ f : K[X], Agree 2 f (tangent z u) →
    X^24 ∣ atCurve f P ∧ Agree 36 (atCurve f Q) (X^35*C p)

theorem evaluate (h : X^36 ∣ atCurve f S) (he : X^n ∣ atCurve f P) (hn : n ≤ 36)
    (H : Plane K) : X^n ∣ atCurve f (P-S*H) := by
  rw [map_sub,map_mul]
  exact dvd_sub he (dvd_mul_of_dvd_left ((pow_dvd_pow _ hn).trans h) _)

theorem read_value (h : X^36 ∣ atCurve f S)
    (he : Agree 36 (atCurve f Q) (X^35*C p)) (hf : f.eval 0 = z)
    (hq : Q = S*T+x K^35*affine a l c) : p = a*z+l := by
  have ht : Agree 36 (atCurve f Q) (X^35*atCurve f (affine a l c)) := by
    unfold Agree
    rw [hq,map_add,map_mul,map_mul,map_pow,atCurve_x,add_sub_cancel_right]
    exact dvd_mul_of_dvd_left h _
  have hv := (he.symm.trans ht).coeff (by decide : 35 < 36)
  rw [show 35 = 0+35 from rfl,coeff_X_pow_mul,coeff_X_pow_mul,coeff_C_zero,
    coeff_zero_eq_eval_zero] at hv
  simpa [affine,hf] using hv

theorem divide_sample (h : Rim 24 P (u+v)) (h' : Rim 36 Q (u+v))
    (hb : b ≠ 0) (h₀ : Sample P Q 0 u p) (h₁ : Sample P Q b v q) :
    ∃ H T : Plane K, ∃ a l c e, Rim 23 H (u+v) ∧ Rim 35 T (u+v) ∧
      P = curve b u v*H+MvPolynomial.C e*x K^24 ∧
      Q = curve b u v*T+x K^35*affine a l c ∧ p = l ∧ q = a*b+l := by
  obtain ⟨f,g,hf,hg,df,dg⟩ := lifts hb u v
  have hf' : f.eval 0 = 0 := by simpa [tangent] using at_zero hf (by decide)
  have hg' : g.eval 0 = b := by simpa [tangent] using at_zero hg (by decide)
  obtain ⟨pf,qf⟩ := h₀ _ hf
  obtain ⟨pg,qg⟩ := h₁ _ hg
  obtain ⟨hm,hs⟩ := curve_shape b u v
  obtain ⟨H,hh,hr,hl⟩ := Rim.divide (n := 1) hm hs h h.vertical_degree (by decide) (by decide)
  obtain ⟨T,ht,hs',hl'⟩ := Rim.divide (n := 1) hm hs h' h'.vertical_degree (by decide) (by decide)
  obtain ⟨U,hu⟩ := interpolate hl hf' (hg'.trans_ne hb)
    (evaluate df pf (by decide) H) (evaluate dg pg (by decide) H)
  obtain ⟨V,hv⟩ := interpolate hl' hf' (hg'.trans_ne hb)
    (evaluate df ((qf.lower (by decide : 35 ≤ 36)).dvd (dvd_mul_right _ _)) (by decide) T)
    (evaluate dg ((qg.lower (by decide : 35 ≤ 36)).dvd (dvd_mul_right _ _)) (by decide) T)
  rw [hu] at hr
  rw [hv] at hs' hl'
  obtain ⟨e,rfl⟩ := constant (unpad hr (m := 0) rfl)
  obtain ⟨a,l,c,rfl⟩ := plane (unpad hs' (m := 1) rfl) (low_of_pad hl')
  have he : Q = curve b u v*T+x K^35*affine a l c := by linear_combination hv
  refine ⟨H,T,a,l,c,e,hh,ht,by linear_combination hu,he,?_,read_value dg qg hg' he⟩
  simpa using read_value df qf hf' he

theorem compare [CharZero K] [IsAlgClosed K]
    (h : Rim 24 P (u+v)) (h' : Rim 36 Q (u+v))
    (hb : b ≠ 0) (h₀ : Sample P Q 0 u p) (h₁ : Sample P Q b v q)
    (hp : p ≠ 0) (hq : q ≠ 0) (hj : J ≠ 0)
    (hs : localJac 24 36 P Q = MvPolynomial.C J*x K^57) : p+q = 0 := by
  obtain ⟨H,T,a,l,c,e,hh,ht,he,hf,rfl,rfl⟩ := divide_sample h h' hb h₀ h₁
  exact endpoints hb hp hq hj he hf hh ht hs

end J2.DoubleRim
