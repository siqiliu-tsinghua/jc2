module

public import J2.Five400.Shared

/-! # Polynomial division by the lifted quintic -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


open FourClusters (atCurve atCurve_border)
open MvPolynomial (pderiv)
open GD (Agree)

variable {M : Plane K → K[X]}


variable {o : Fin 5 → Point K} {b₀ : Point K}
    {ζ μ η : Fin 5 → K[X]} {ξ : Fin 5 → K}

section
omit [CharZero K] [IsAlgClosed K]

theorem Band.unpad {d : ℤ} (h : Band (x K^n*P) d) : Band P (d-n) := by
  refine ⟨by simpa only [mul_one] using h.bound.unpad_dir,?_⟩
  intro e he
  have hv : entry (x K^n*P) (e 0+n) (e 1) ≠ 0 := by
    rw [entry_pad,entry,idx_eta]; exact MvPolynomial.mem_support_iff.mp he
  have ht := (h.bound_grid hv).2
  push_cast at ht ⊢
  omega

theorem Band.constant (h : Band P 0) : P = MvPolynomial.C (entry P 0 0) := by
  apply slice_ext
  intro j
  ext i
  rw [← along_C,slice_along,slice_coeff]
  by_cases he : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := he
    simp
  have hv : entry P i j = 0 := by
    by_contra hn
    have := h.bound_grid hn
    omega
  rw [hv]
  split
  · rw [coeff_C,ite_eq_right (by omega)]
  exact (coeff_zero _).symm

theorem pull_slice (p : K[X]) (P : Plane K) :
    slice (pull p P) 0 = atCurve p P ∧
    slice (pull p P) 1 = X^6*atCurve p (pderiv 1 P) := by
  obtain ⟨B,hB⟩ := taylor p P
  have h₂ (k : ℕ) (hk : k < 2) : slice (y K^2*B) k = 0 := by
    rw [slice_mul]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [slice_y_pow,ite_eq_right (by omega),zero_mul]
  rw [hB,slice_add,slice_add,slice_add,slice_add,slice_x_pow_mul,slice_x_pow_mul,
    slice_x_pow_mul,slice_x_pow_mul,h₂ _ (by decide),h₂ _ (by decide),
    slice_along,slice_along,← pow_one (y K),slice_along_term,slice_along_term]
  simp

theorem Terminal.values (h : Terminal P Q U V p z u J d) :
    atCurve p P = X^57*slice U 0 ∧ atCurve p Q = X^76*slice V 0 ∧
      atCurve p (pderiv 1 P) = X^51*slice U 1 := by
  obtain ⟨h₁,h₂⟩ := pull_slice p P
  have h₃ := (pull_slice p Q).1
  rw [h.first,slice_x_pow_mul] at h₁ h₂
  rw [h.second,slice_x_pow_mul] at h₃
  refine ⟨h₁.symm,h₃.symm,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 6 (X_ne_zero : (X : K[X]) ≠ 0))
  rw [← h₂,← mul_assoc,← pow_add]

theorem Fitted.divide (h : Fitted P Q R G f l J M o) (hn : n ≤ 81) (hb : Band T n)
    (hv : ∀ i, X^n ∣ atCurve (o i).p T) :
    ∃ H c, T = G*H+x K^n*MvPolynomial.C c ∧ Band H ((n:ℤ)-5) := by
  obtain ⟨H,R,he,hr,hh,hR⟩ := h.quintic.band.divide h.quintic.monic (by decide) hb
  have hdiv : x K^n ∣ R := by
    apply FourClusters.interpolate_at (η := centres o) (k := 4) h.sep hr
    intro i
    have ht := hv i
    rw [he,map_add,map_mul] at ht
    exact (dvd_add_right (dvd_mul_of_dvd_left ((pow_dvd_pow X hn).trans (h.fits i)) _)).mp ht
  obtain ⟨S,rfl⟩ := hdiv
  have hs : Band S 0 := hR.unpad.widen (by omega) (by simp)
  exact ⟨H,_,by rw [he,hs.constant],hh⟩

end

section
omit [CharZero K] [IsAlgClosed K]

/-- The slope and the residue have a constant product. Clear the two
units before using the fourth-order identity. -/
private theorem corrected (hb : b ≠ 0) (hd : D.eval 0 ≠ 0) (he : b*e = a*c)
    (hs : Agree 6 (D*f) (C c))
    (hr : Agree 4 (C b*B) (C a*(f*A)))
    (hw : Agree 81 (X^51*A) (D*W)) :
    X^80 ∣ X^76*B-C e*(X^25*W) := by
  have hc : IsCoprime X (C b*D) := by
    simpa using coprime_linear (show (C b*D).eval 0 ≠ 0 by
      rw [eval_mul,eval_C]; exact mul_ne_zero hb hd)
  apply hc.pow_left.dvd_of_dvd_mul_left
  obtain ⟨p,hp⟩ := hr
  obtain ⟨q,hq⟩ := hs
  obtain ⟨L,hL⟩ := hw
  have ht : C b*C e = C a*C c := by rw [← map_mul,← map_mul,he]
  refine ⟨D*p+C a*X^2*q*A+C a*C c*X^26*L,?_⟩
  linear_combination D*X^76*hp + C a*X^76*A*hq + C a*C c*X^25*hL - D*X^25*W*ht

private theorem quotient_slope (hp : P = G*H+x K^60*MvPolynomial.C c)
    (hg : X^81 ∣ atCurve p G) :
    Agree 81 (atCurve p (pderiv 1 P)) (atCurve p (pderiv 1 G)*atCurve p H) := by
  rw [hp]
  have hx : pderiv 1 (x K^60*MvPolynomial.C c) = 0 := by simp [x]
  rw [map_add,hx,add_zero,Derivation.leibniz]
  simp only [smul_eq_mul,map_add,map_mul]
  unfold Agree
  convert dvd_mul_of_dvd_left hg (atCurve p (pderiv 1 H)) using 1
  ring

end

structure Relations (P Q G H T : Plane K) (c d e : K) : Prop where
  first : P = G*H+x K^60*MvPolynomial.C c
  second : Q = G*T+x K^80*MvPolynomial.C d+MvPolynomial.C e*(x K^25*H)
  small : Band H 55
  large : Band T 75
  ne : e ≠ 0

theorem Fitted.relations (h : Fitted P Q R G f l J M o) :
    ∃ H T c d e, Relations P Q G H T c d e := by
  obtain ⟨w,hw⟩ := h.shared
  have hp (i : Fin 5) : X^60 ∣ atCurve (o i).p P := by
    rw [(h.sites i).t.values.1,show 60 = 57+3 by rfl,pow_add]
    exact mul_dvd_mul (dvd_refl _) (hw i).low
  obtain ⟨H,c,hH,hb⟩ := h.divide (by decide : 60 ≤ 81) h.low hp
  let a := 4*w+8/3
  let b := 3*w+3
  let m := mass (centres o) (weights o)
  have hn : a ≠ 0 ∧ b ≠ 0 := by
    have he := (hw 0).source.symm.trans_ne h.data.jn
    unfold a b
    constructor <;> intro ht <;> apply he <;> rw [ht] <;> ring
  let e := a*m/b
  have hq (i : Fin 5) : X^80 ∣ atCurve (o i).p (Q-MvPolynomial.C e*(x K^25*H)) := by
    obtain ⟨_,hq,hs⟩ := (h.sites i).t.values
    have hv := quotient_slope hH (h.fits i)
    rw [hs] at hv
    rw [map_sub,map_mul,FourClusters.atCurve_C,map_mul,map_pow,FourClusters.atCurve_x,hq]
    exact corrected hn.2 (h.slope_ne i) (mul_div_cancel₀ _ hn.2)
      (h.quintic.slope i) (hw i).ratio hv
  have hq' : Band (Q-MvPolynomial.C e*(x K^25*H)) 80 := by
    exact h.high.sub ((((Band.left K).pow 25).mul hb).scale e)
  obtain ⟨T,d,hT,hb'⟩ := h.divide (by decide : 80 ≤ 81) hq' hq
  exact ⟨H,T,c,d,e,hH,sub_eq_iff_eq_add.mp hT,hb,hb',
    div_ne_zero (mul_ne_zero hn.1 h.family.mass_ne) hn.2⟩

end J2.Five400
