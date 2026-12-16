module

public import J2.SixPair.Outputs

/-! # The actual inhomogeneous term is a scalar times the mother and its clock -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}
  {S : Plane K} {g : K[X]} {A : ℤ}

theorem tail_bracket (he : localJac 14 21 P Q = MvPolynomial.C J*x K^29)
    (ht : tail v P Q = x K^29*T) :
    localJac 14 13 P T = MvPolynomial.C (2*J)*Q := by
  have h₁ : localJac 14 42 P (tail v P Q) = x K^29*(MvPolynomial.C (2*J)*Q) := by
    rw [tail,localJac_sub,bracket,he,localJac_C_mul,last_bracket,map_mul]
    ring
  have h₂ : localJac 14 42 P (x K^29*T) = x K^29*localJac 14 13 P T :=
    localJac_pad (by decide : (13:ℤ) ≤ 42) 14 P T
  rw [ht,h₂] at h₁
  exact mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) h₁

variable [CharZero K] [IsAlgClosed K]

theorem Frame.tail_row (h : Frame γ P Q R f J) (hz : f.rootMultiplicity 1 = 6)
    (ht : tail v P Q = x K^29*T) (hc : Clock 6 7 f g 1) :
    border T = -(C J*f*g) := by
  have he := congrArg border (tail_bracket h.equation ht)
  rw [border_localJac,h.first,map_mul,border_C,h.second,derivative_pow] at he
  have hk := hc.eqn
  norm_num at he hk
  simp only [map_ofNat] at he
  let W := border T+C J*f*g
  have hr : RowRel 14 13 (f^2) W := by
    rw [RowRel,derivative_pow,show W = _ from rfl,derivative_add,derivative_mul,
      derivative_C_mul]
    norm_num
    simp only [map_ofNat]
    linear_combination he - 2*C J*f^2*hk
  have hw : W = 0 := by
    by_contra hn
    obtain ⟨z,hs⟩ := (h.base hz).light
    have hh := hr.orders (by decide) (pow_ne_zero _ h.monic.ne_zero) hn
      (by rw [natDegree_pow,h.degree]; decide) z
    rw [order_pow h.monic.ne_zero,hs] at hh
    omega
  exact add_eq_zero_iff_eq_neg.mp hw

theorem Frame.tail_degree (h : Frame γ P Q R f J) (hz : f.rootMultiplicity 1 = 6)
    (ht : tail v P Q = x K^29*T) : (border T).natDegree = 26 := by
  obtain ⟨g,hc⟩ := h.clock
  have hg (t : K) (he : f.rootMultiplicity t = 6) : 0 < g.rootMultiplicity t :=
    (rootMultiplicity_pos hc.nonzero).mpr (hc.at_root
      ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [he]; decide))).1
  have hu := hg 0 h.zero
  have hv := hg 1 hz
  have hh := Cover.two_orders hc.nonzero (zero_ne_one : (0:K) ≠ 1)
  have hd := hc.degree (by rw [h.degree]; decide) (by omega)
  rw [h.tail_row hz ht hc,natDegree_neg,mul_assoc,natDegree_C_mul h.jn,
    natDegree_mul h.monic.ne_zero hc.nonzero]
  rw [h.degree] at hd ⊢
  omega

end J2.SixPair
