module

public import J2.TwoEighty.Duo
public import J2.TwoEighty.TripleLaw

/-! # Opposite fourth powers preclude cancellation on the two triple branches -/

@[expose] public section
noncomputable section
namespace J2.TwoEighty
open Polynomial Cover Residue Cluster Opposite

variable {K : Type*} [Field K] {P Q H G R : Plane K} {f : Polynomial K}
    {J z a b c d t u v : K} {k r s p i : ℕ}variable {g : K[X]} {l m w : K}

variable [CharZero K] [IsAlgClosed K]

theorem slope (ha : a ≠ 0) (hJ : J ≠ 0) (hne : t ≠ b)
    (hp : border P = (C z*f)^2) (hq : border Q = (C z*f)^5)
    (he : f = (X-C t)^3*(X-C b)^3)
    (h : Chart (center t P) (center t Q) 2 5 8 4 3)
    (hj : localJac 16 40 P Q = MvPolynomial.C J*x K^52) :
    ∃ u v : K, ∀ w j y : K,
      Value (center t (P^2)) (center t (corrected a t u v b w j*Q)) 12 140 13 y →
      ∃ r : K, 2*y = 4*a^3*(t-b)*(z*(t-b)^3)*r ∧
        25*(z*(t-b)^3)^7*r^4 = -16*(5*J) := by
  obtain ⟨U,V,path,h',T⟩ := h.forced (a := 13) (b := 5) (by decide +kernel) (by decide) rfl
  obtain ⟨u,v,S,hc⟩ := path.carry_denominator
  refine ⟨u,v,?_⟩
  intro w j y' hv
  have hj' : localJac (↑(2*8:ℕ)) (↑(5*8:ℕ)) (center t P) (center t Q) =
      MvPolynomial.C J*x K^52 := by
    change localJac 16 40 _ _ = _
    rw [center,localJac_subst_y,hj]
    simp [y]
  have hf : C z*f = (X-C t)^3*(C z*(X-C b)^3) := by rw [he]; ring
  have form := T.endForm h' path hp hq hj' hf (d := 1) rfl (by decide) rfl
  simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,Nat.cast_one,div_one] at form
  obtain ⟨F,G,term⟩ := form.compress (by norm_num [hJ]) (by decide) (by decide)
    (by decide) (q := 4) rfl
  obtain ⟨W,hW,hw⟩ := probe_test a t u v b w j S
  have hd : (initialCol (U^2) 13 5 (2*(2*3))).natDegree = 2*(2*3) := by
    rw [T.first.initial_power,natDegree_pow,form.da]
  have hc₂ : Carry (center t (P^2)) (center t Q) (U^2) V u (MvPolynomial.C v+x K*S) := hc 2
  obtain ⟨R,hR,hr,hdiv⟩ := hc₂.leading hv (by decide) T.ap T.bp (T.first.inward_power 2)
    T.second hW rfl (by decide) hd
  rw [hw,T.first.initial_power] at hdiv
  rw [T.first.initial_power] at hr
  exact triple_law term
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) (sub_ne_zero.mpr hne)) hR hr hdiv

theorem Duo.false (h : Duo P Q f a t b z J) : False := by
  have he := pair_factor h.monic h.degree h.ne h.order_t h.order_b
  obtain ⟨u,v,h₁⟩ := slope h.center_ne h.jac h.ne h.hp h.hq he h.first h.source
  rw [mul_comm] at he
  obtain ⟨w,j,h₂⟩ := slope h.center_ne h.jac h.ne.symm h.hp h.hq he h.second h.source
  obtain ⟨p,q,hp,hq,hs⟩ := h.values u v w j
  obtain ⟨r,hr,hr'⟩ := h₁ _ _ _ hp
  obtain ⟨s,hs',hs''⟩ := h₂ _ _ _ hq
  have hsum : r+s = 0 := by
    apply mul_left_cancel₀ (show 4*a^3*z*(t-b)^4 ≠ 0 from by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h.center_ne))
        h.nz) (pow_ne_zero _ (sub_ne_zero.mpr h.ne)))
    linear_combination 2*hs-hr-hs'
  rw [show s = -r by linear_combination hsum,show b-t = -(t-b) by ring] at hs''
  exact h.jac (by linear_combination (hr'+hs'')/160)

theorem fourth (h : Branch P Q H z 56 2 5 42 14 7 2 14 5 6) : False := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := frame (p := 2) h (by decide) rfl (by decide) (by decide)
  obtain ⟨_,_,_,_,_,_,_,ht⟩ := h.duo
  exact ht.false

end J2.TwoEighty
