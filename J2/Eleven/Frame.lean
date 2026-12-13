module

public import J2.Eleven.Cases
public import J2.Light.Dual

/-! # Reversing a regular table to expose its angular polynomials -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {P Q R W : Plane K} {J β : K} {n γ i j : ℕ}
open Moment Residue Light

structure Frame (n : ℕ) (P : Plane K) : Prop where
  box : Box P (3*n) (12*n)
  low : Bound (inward 1 4) P (-↑(11*n:ℕ))

def angular (n : ℕ) : Plane K →ₗ[K] Plane K :=
  (reindex (dir 1 4) (13*n) 1).comp (Moment.turn (3*n) (12*n))

theorem angular_monomial (d : Exponent) (a : K) (n : ℕ) (hi : d 0 ≤ 3*n) (hj : d 1 ≤ 12*n) :
    angular n (MvPolynomial.monomial d a) =
      MvPolynomial.monomial (idx (4*d 0+d 1-11*n) (3*n-d 0)) a := by
  rw [angular,LinearMap.comp_apply,Moment.turn_monomial,reindex_monomial,wt_dir,idx_left,idx_right]
  congr 3
  omega

theorem angular_hit (h : Frame n P) {d : Exponent} (hd : d ∈ (angular n P).support) :
    ∃ v ∈ P.support, d = idx (4*v 0+v 1-11*n) (3*n-v 0) := by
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
    Bound (dir 1 4) (Moment.turn (3*n) (12*n) P) (13*n) := by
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

theorem Frame.slice (h : Frame n P) (hp : border P = (X^11*(X-C β))^n) :
    J2.slice (angular n P) (3*n) = (X-C β)^n := by
  rw [mul_pow,← pow_mul] at hp
  ext k
  rw [slice_coeff,← coeff_X_pow_mul _ (11*n),← hp,border_coeff]
  change entry _ _ _ = entry P 0 (k+11*n)
  by_cases hk : k ≤ n
  · exact (h.bound.reindex_entry (i := n-k) (u := k) (j := 3*n) (by omega)).trans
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

theorem frame_equation [CharZero K] (h : Column P Q f J)
    (hp : Frame 3 P) (hq : Frame 4 Q) :
    localJac 3 4 (angular 3 P) (angular 4 Q) = MvPolynomial.C J*y K := by
  have hv := hp.box.turn_eqn hq.box (i := 19) h.equation (by decide :
    (↑(3*3:ℕ):ℤ)+↑(3*4:ℕ)-19 = ↑(1:ℕ)+1)
  have hx : inward (-4) (-1) = dir 1 4 := by rfl
  have hb := hp.bound
  have hc := hq.bound
  rw [← hx] at hb hc
  have hw := reindex_inward hb hc (12*3) (12*4)
  norm_num at hv hw
  rw [hv,hx,map_neg,neg_neg] at hw
  have hz : MvPolynomial.C J*x K^83*y K =
      MvPolynomial.monomial (idx 83 1) J := by
    rw [monomial_pair,idx_left,idx_right,pow_one]
    exact mul_assoc _ _ _
  rw [hz,reindex_term,wt_dir,idx_left,idx_right] at hw
  norm_num at hw
  exact hw

theorem Data.frames [CharZero K] [IsAlgClosed K] (h : Data γ P Q R f J)
    (hv : Regular P Q) : Frame 3 P ∧ Frame 4 Q :=
  ⟨⟨hv.first,h.tie.first⟩,⟨hv.second,h.tie.second⟩⟩

end J2.Eleven
