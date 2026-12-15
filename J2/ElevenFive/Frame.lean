module

public import J2.ElevenFive.Arc
public import J2.Moment.Turn
public import J2.Light.Reflect

/-! # Turning the 33 and 55 rows into a degree twelve and degree twenty angle -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial Moment Residue Light

variable {K : Type*} [Field K] {P Q R S H B : Plane K} {f : Polynomial K}
    {J z a b β c d : K} {γ m n i j : ℕ}

structure Frame (n : ℕ) (P : Plane K) : Prop where
  box : Box P (4*n) (12*n)
  low : Bound (inward 1 3) P (-↑(11*n:ℕ))

def angular (n : ℕ) : Plane K →ₗ[K] Plane K :=
  (reindex (dir 1 3) (13*n) 1).comp (Moment.turn (4*n) (12*n))

theorem angular_monomial (d : Exponent) (a : K) (n : ℕ) (hi : d 0 ≤ 4*n) (hj : d 1 ≤ 12*n) :
    angular n (MvPolynomial.monomial d a) =
      MvPolynomial.monomial (idx (3*d 0+d 1-11*n) (4*n-d 0)) a := by
  rw [angular,LinearMap.comp_apply,Moment.turn_monomial,reindex_monomial,wt_dir,idx_left,idx_right]
  congr 3
  omega

theorem angular_hit (h : Frame n P) {d : Exponent} (hd : d ∈ (angular n P).support) :
    ∃ v ∈ P.support, d = idx (3*v 0+v 1-11*n) (4*n-v 0) := by
  rw [angular,LinearMap.comp_apply] at hd
  obtain ⟨t,ht,rfl⟩ := reindex_hit hd
  obtain ⟨v,hv,rfl⟩ := Moment.turn_hit ht
  have hl := h.box.left _ hv
  have hr := h.box.right _ hv
  rw [wt_axis] at hl hr
  refine ⟨v,hv,?_⟩
  rw [wt_dir,idx_left,idx_right]
  congr 1
  omega

theorem Frame.bound (h : Frame n P) :
    Bound (dir 1 3) (Moment.turn (4*n) (12*n) P) (13*n) := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := Moment.turn_hit hd
  have hl := h.box.left _ hv
  have hr := h.box.right _ hv
  have hw := h.low _ hv
  rw [wt_axis] at hl hr
  rw [wt_inward] at hw
  rw [wt_dir,idx_left,idx_right]
  omega

theorem Frame.vertical (_h : Frame n P) :
    Bound (axis 1) (angular n P) (↑(4*n:ℕ)) :=
  reindex_y _ (turn_bound ..).right

theorem Frame.vanish (h : Frame n P) (hi : i < n) :
    (coeffX (angular n P) i).coeff 0 = 0 := by
  rw [coeffX_coeff]
  by_contra he
  obtain ⟨v,hv,he'⟩ := angular_hit h (MvPolynomial.mem_support_iff.mpr he)
  have hl := h.box.left _ hv
  rw [wt_axis] at hl
  rw [idx_eq_iff] at he'
  omega

theorem Frame.slice (h : Frame n P) (hp : border P = (X^11*(X-C β))^n) :
    J2.slice (angular n P) (4*n) = (X-C β)^n := by
  rw [mul_pow,← pow_mul] at hp
  ext k
  rw [slice_coeff,← coeff_X_pow_mul _ (11*n),← hp,border_coeff]
  change entry _ _ _ = entry P 0 (k+11*n)
  by_cases hk : k ≤ n
  · exact (h.bound.reindex_entry (i := n-k) (u := k) (j := 4*n) (by omega)).trans
      (h.box.read (by omega) (by omega))
  rw [show entry (angular n P) k (4*n) = 0 by
    by_contra he
    have hh := h.bound.invert_level _ (MvPolynomial.mem_support_iff.mpr he)
    rw [wt_dir,idx_left,idx_right] at hh
    omega]
  symm
  by_contra he
  have := h.box.right _ (MvPolynomial.mem_support_iff.mpr he)
  rw [wt_axis,idx_right] at this
  omega

theorem Frame.degree (h : Frame n P) (hp : border P = (X^11*(X-C β))^n)
    (hβ : β ≠ 0) : (border (angular n P)).natDegree = 4*n := by
  refine le_antisymm (by simpa using h.vertical.horizontal_degree 0) ?_
  apply le_natDegree_of_ne_zero
  rw [← slice_border,h.slice hp,eval_pow,eval_sub,eval_X,eval_C,zero_sub]
  exact pow_ne_zero _ (neg_ne_zero.mpr hβ)



theorem Frame.first_top [CharZero K] (h : Frame 3 P)
    (hp : border P = (X^11*(X-C β))^3) (hβ : β ≠ 0) :
    (coeffX (angular 3 P) 1).coeff 12 ≠ 0 := by
  rw [coeffX_coeff,← slice_coeff,h.slice hp]
  have hz := congrArg (fun p => p.eval 0) (derivative_pow (X-C β) 3)
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at hz
  simp at hz
  rw [hz]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hβ)

theorem Frame.double (h : Frame 5 Q) (hi : i < 2) :
    X^2 ∣ coeffX (angular 5 Q) i := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra he
  obtain ⟨v,hv,he'⟩ := angular_hit h (MvPolynomial.mem_support_iff.mpr he)
  rw [idx_eq_iff] at he'
  omega

theorem Column.frame_equation [CharZero K] (h : Column P Q f J)
    (hp : Frame 3 P) (hq : Frame 5 Q) :
    localJac 3 5 (angular 3 P) (angular 5 Q) = MvPolynomial.C J*y K^2 := by
  have hv := hp.box.turn_eqn hq.box (i := 29) h.equation (by decide :
    (↑(4*3:ℕ):ℤ)+↑(4*5:ℕ)-29 = ↑(2:ℕ)+1)
  have hx : inward (-3) (-1) = dir 1 3 := by rfl
  have hb := hp.bound
  have hc := hq.bound
  rw [← hx] at hb hc
  have hw := reindex_inward hb hc (12*3) (12*5)
  norm_num at hv hw
  rw [hv,hx,map_neg,neg_neg] at hw
  have hz : MvPolynomial.C J*x K^95*y K^2 =
      MvPolynomial.monomial (idx 95 2) J := by
    rw [monomial_pair,idx_left,idx_right]
    exact mul_assoc _ _ _
  rw [hz,reindex_term,wt_dir,idx_left,idx_right] at hw
  norm_num at hw
  exact hw

theorem frame_equation [CharZero K] (h : Data P Q R f J)
    (hp : Frame 3 P) (hq : Frame 5 Q) :
    localJac 3 5 (angular 3 P) (angular 5 Q) = MvPolynomial.C J*y K^2 :=
  h.column.frame_equation hp hq

end J2.ElevenFive
