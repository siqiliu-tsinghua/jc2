module

public import J2.Section.Regular

/-! # The Jacobian identity on a rational section of a constant fibre -/

@[expose] public section
noncomputable section
namespace J2.Section
open Polynomial TwoRoots

variable {K : Type*} [Field K] {P Q : Plane K} {A B D H R : Polynomial K}
    {f g : RatPlane K} {a b t : K}
    {J c : K}

theorem Over.differential (h : Over H f) (hh : H ≠ 0) :
    ∃ g, Differential 0 f g := by
  obtain ⟨m,R,hr⟩ := h
  have he : f = embed K (along R) / embed K (along (H^m)) := by
    change f = poly K R / poly K (H^m)
    rw [map_pow,hr,mul_div_cancel_left₀ _ (pow_ne_zero _ (nz hh))]
  rw [he]
  exact Differential.exists_div _ _ (nz (pow_ne_zero _ hh))

theorem bracket (hj : jac P Q = MvPolynomial.C J) (h : Differential 0 f g)
    (hp : poly K (C c) = graph f P) (hq : poly K B = poly K H*graph f Q) :
    poly K (derivative B*H-B*derivative H)*graph f (MvPolynomial.pderiv 1 P) =
      -base K J*poly K H^2 := by
  have hx : Differential 0 (poly K X) 1 := by
    rw [poly_X]
    simpa [x] using Differential.of_poly 0 (x K)
  have hv := ((hx.chain h P).read (P := along (C c)) hp)
  have hw := (((Differential.of_poly 0 (along H)).mul (hx.chain h Q)).read (P := along B) hq)
  rw [along_dx,derivative_C,map_zero,map_zero,mul_one] at hv
  rw [along_dx,along_dx,mul_one] at hw
  change poly K (derivative B) = poly K (derivative H)*graph f Q + poly K H*_
    at hw
  have he := congrArg (graph f) hj
  rw [jac,map_sub,map_mul,map_mul] at he
  unfold graph at *
  rw [at_C] at he
  rw [map_sub,map_mul,map_mul,hw,hq]
  linear_combination -(poly K H)^2*he -
    (poly K H)^2*atPair (base K) (poly K X) f (MvPolynomial.pderiv 1 Q)*hv

theorem wronskian [CharZero K] [IsAlgClosed K] (hd : 2 ≤ H.natDegree)
    (hn : J ≠ 0) (hH : H ≠ 0) (hs : ∀ t, H.IsRoot t →
      B.eval t ≠ 0 ∧ (derivative H).eval t ≠ 0) {m : ℕ}
    (he : (derivative B*H-B*derivative H)*A = C J*H^m) : False := by
  let W := derivative B*H-B*derivative H
  have hw : W ≠ 0 := left_ne_zero_of_mul (he.trans_ne (mul_ne_zero (C_ne_zero.mpr hn)
    (pow_ne_zero _ hH)))
  have hc : W.natDegree = 0 := by
    by_contra hn'
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root W (by rw [degree_eq_natDegree hw]; simp [hn'])
    have hz := congrArg (eval t) he
    change W.eval t = 0 at ht
    rw [eval_mul,eval_mul,eval_C,eval_pow,ht,zero_mul] at hz
    have hr : H.IsRoot t := by
      by_contra hu
      exact mul_ne_zero hn (pow_ne_zero _ hu) hz.symm
    obtain ⟨hb,hg⟩ := hs t hr
    exact mul_ne_zero hb hg (by simpa [W,show H.eval t = 0 from hr] using ht)
  have ht := derivative_eq_zero.mpr hc
  have hv : derivative (derivative H) ≠ 0 := by rw [Ne,derivative_eq_zero,natDegree_derivative]; omega
  have hh : H ∣ W*derivative (derivative H) := by
    refine ⟨derivative B*derivative (derivative H)-derivative (derivative B)*derivative H,?_⟩
    dsimp [W] at ht ⊢
    rw [map_sub,derivative_mul,derivative_mul] at ht
    linear_combination derivative H * ht
  have hl := natDegree_le_of_dvd hh (mul_ne_zero hw hv)
  rw [natDegree_mul hw hv,hc,natDegree_derivative,natDegree_derivative] at hl
  omega

/-- If the section only has poles over H, then the second output cannot
have genuine simple poles at every zero of H on a constant first fibre. -/
theorem no_simple_poles [CharZero K] [IsAlgClosed K] (hk : Keller P Q)
    (h : Over H f) (hd : 2 ≤ H.natDegree)
    (hp : poly K (C c) = graph f P) (hq : poly K B = poly K H*graph f Q)
    (hs : ∀ t, H.IsRoot t → B.eval t ≠ 0 ∧ (derivative H).eval t ≠ 0) : False := by
  obtain ⟨J,hj,he⟩ := hk
  have hh : H ≠ 0 := by intro h; rw [h,natDegree_zero] at hd; omega
  obtain ⟨g,hg⟩ := h.differential hh
  have ht := bracket he hg hp hq
  obtain ⟨n,A,ha⟩ := h.apply (MvPolynomial.pderiv 1 P)
  apply wronskian hd (neg_ne_zero.mpr hj) hh hs (A := A) (m := n+2)
  apply inject K
  rw [map_mul,ha,mul_left_comm,ht,map_mul,poly_C,map_neg,map_pow,pow_add]
  ring

end J2.Section
