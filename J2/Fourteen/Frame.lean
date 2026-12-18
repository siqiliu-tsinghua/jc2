module

public import J2.Fourteen.Arc
public import J2.Moment.Turn
public import J2.Light.Reflect

/-! # Turning the fourteenfold root into an angle of degrees twelve and fifteen -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Moment Residue Light

variable {K : Type*} [Field K] {P Q R S H B : Plane K} {f : Polynomial K}
    {J z a b β c d : K} {γ m n i j : ℕ}

structure Frame (n : ℕ) (P : Plane K) : Prop where
  box : Box P (3*n) (18*n)
  low : Bound (inward 1 5) P (-↑(14*n:ℕ))

theorem narrow (h : Box P (3*n) (15*n)) (ht : Bound (inward 1 5) P (-↑(14*n:ℕ))) :
    Frame n P :=
  ⟨⟨h.left,h.right.mono (by omega)⟩,ht⟩

def angular (n : ℕ) : Plane K →ₗ[K] Plane K :=
  (reindex (dir 1 5) (19*n) 1).comp (Moment.turn (3*n) (18*n))

theorem angular_monomial (d : Exponent) (a : K) (n : ℕ) (hi : d 0 ≤ 3*n) (hj : d 1 ≤ 18*n) :
    angular n (MvPolynomial.monomial d a) =
      MvPolynomial.monomial (idx (5*d 0+d 1-14*n) (3*n-d 0)) a := by
  rw [angular,LinearMap.comp_apply,Moment.turn_monomial,reindex_monomial,wt_dir,idx_left,idx_right]
  congr 5
  omega

theorem angular_hit (h : Frame n P) {d : Exponent} (hd : d ∈ (angular n P).support) :
    ∃ v ∈ P.support, d = idx (5*v 0+v 1-14*n) (3*n-v 0) := by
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
    Bound (dir 1 5) (Moment.turn (3*n) (18*n) P) (19*n) := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := Moment.turn_hit hd
  have hl := h.box.left _ hv
  have hr := h.box.right _ hv
  have hw := h.low _ hv
  rw [wt_axis] at hl hr
  rw [wt_inward] at hw
  rw [wt_dir,idx_left,idx_right]
  omega

theorem Frame.narrow_bound (h : Frame n P) (b : Box P (3*n) (15*n)) :
    Bound (dir 1 5) (Moment.turn (3*n) (15*n) P) (16*n) := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := Moment.turn_hit hd
  have hl := b.left _ hv
  have hr := b.right _ hv
  have hw := h.low _ hv
  rw [wt_axis] at hl hr
  rw [wt_inward] at hw
  rw [wt_dir,idx_left,idx_right]
  omega

theorem Frame.narrow_eq (_h : Frame n P) (b : Box P (3*n) (15*n)) :
    angular n P = reindex (dir 1 5) (16*n) 1 (Moment.turn (3*n) (15*n) P) := by
  rw [P.as_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hl := b.left d hd
  have hr := b.right d hd
  rw [wt_axis] at hl hr
  rw [angular_monomial _ _ _ (by omega) (by omega),Moment.turn_monomial,reindex_monomial,
    wt_dir,idx_left,idx_right]
  congr 5
  omega

theorem Frame.vertical (_h : Frame n P) :
    Bound (axis 1) (angular n P) (↑(3*n:ℕ)) :=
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

theorem Frame.slice (h : Frame n P) (hp : border P = (X^14*(X-C β))^n) :
    J2.slice (angular n P) (3*n) = (X-C β)^n := by
  rw [mul_pow,← pow_mul] at hp
  ext k
  rw [slice_coeff,← coeff_X_pow_mul _ (14*n),← hp,border_coeff]
  change entry _ _ _ = entry P 0 (k+14*n)
  by_cases hk : k ≤ 4*n
  · exact (h.bound.reindex_entry (i := 4*n-k) (u := k) (j := 3*n) (by omega)).trans
      (h.box.read (by omega) (by omega))
  rw [show entry (angular n P) k (3*n) = 0 by
    by_contra he
    have hh := h.bound.invert_level _ (MvPolynomial.mem_support_iff.mpr he)
    rw [wt_dir,idx_left,idx_right] at hh
    omega]
  symm
  by_contra he
  have := h.box.right _ (MvPolynomial.mem_support_iff.mpr he)
  rw [wt_axis,idx_right] at this
  omega

theorem Frame.degree (h : Frame n P) (hp : border P = (X^14*(X-C β))^n)
    (hβ : β ≠ 0) : (border (angular n P)).natDegree = 3*n := by
  refine le_antisymm (by simpa using h.vertical.horizontal_degree 0) ?_
  apply le_natDegree_of_ne_zero
  rw [← slice_border,h.slice hp,eval_pow,eval_sub,eval_X,eval_C,zero_sub]
  exact pow_ne_zero _ (neg_ne_zero.mpr hβ)

theorem frame_equation [CharZero K] (h : Marked P Q f J)
    (hp : Frame 4 P) (hq : Frame 5 Q) :
    localJac 4 5 (angular 4 P) (angular 5 Q) = MvPolynomial.C J*y K := by
  have hv := hp.box.turn_eqn hq.box (i := 25) h.equation (by decide :
    (↑(3*4:ℕ):ℤ)+↑(3*5:ℕ)-25 = ↑(1:ℕ)+1)
  have hx : inward (-5) (-1) = dir 1 5 := by rfl
  have hb := hp.bound
  have hc := hq.bound
  rw [← hx] at hb hc
  have hw := reindex_inward hb hc (18*4) (18*5)
  norm_num at hv hw
  rw [hv,hx,map_neg,neg_neg] at hw
  have hz : MvPolynomial.C J*x K^161*y K =
      MvPolynomial.monomial (idx 161 1) J := by
    rw [monomial_pair,idx_left,idx_right,pow_one]
    exact mul_assoc _ _ _
  rw [hz,reindex_term,wt_dir,idx_left,idx_right] at hw
  norm_num at hw
  exact hw

end J2.Fourteen
