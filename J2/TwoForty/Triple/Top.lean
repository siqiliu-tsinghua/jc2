module

public import J2.TwoForty.Triple.Subtract

/-! # Identifying the first inhomogeneous row by the simple clock -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial Residue

variable {K : Type*} [Field K] {P Q W : Plane K} {f : Polynomial K} {J c d e : K} {i j : ℕ}

variable [CharZero K]

omit [CharZero K] in
theorem solution {T : Polynomial K} {t w : K}
    (ht : 9*T*derivative f-4*f*derivative T = C t) (he : w*t = -J) :
    let U := C w*f^6*T
    12*f^3*derivative U-derivative (f^3)*(33*U) = C (3*J)*f^8 := by
  have hc : C w*C t = -C J := by rw [← map_mul,he,map_neg]
  dsimp only
  norm_num [derivative_mul,derivative_pow,map_ofNat]
  linear_combination -3*C w*f^8*ht-3*f^8*hc

theorem Fourfold.top (h : Fourfold P Q f J)
    (he : corrected P Q 4 c d e = x K^15*W) :
    (border W).natDegree = 33 := by
  obtain ⟨V,hV,hv⟩ := h.bracket c d e
  have hp := localJac_pad (show (33:ℤ) ≤ 48 by decide) 12 P W
  rw [show ((48:ℤ)-33).toNat = 15 by decide] at hp
  rw [he,hp] at hV
  have hw := congrArg border (mul_left_cancel₀ (pow_ne_zero 15
    (MvPolynomial.X_ne_zero 0 : x K ≠ 0)) hV)
  rw [border_localJac,hv] at hw
  obtain ⟨T,t,ht,hd,hs⟩ := h.clock
  let w := -J/t
  have hn : w ≠ 0 := div_ne_zero (neg_ne_zero.mpr h.jn) ht
  let U := C w*f^6*T
  have hU : 12*border P*derivative U-derivative (border P)*(33*U) = C (3*J)*f^8 := by
    rw [h.first]
    exact solution hs (div_mul_cancel₀ (-J) ht)
  have hr : RowRel 12 33 (border P) (border W-U) := by
    norm_num [RowRel] at hw hU ⊢
    linear_combination hw-hU
  have hz : border W-U = 0 := by
    by_contra hm
    have hx := hr.orders (by decide) h.nz hm (by rw [h.deg];decide) 0
    rw [h.order12] at hx
    norm_num at hx
    omega
  have hT : T ≠ 0 := fun hz => by simp [hz] at hd
  rw [sub_eq_zero.mp hz,show U = _ from rfl,natDegree_mul
    (mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ h.ne)) hT,
    natDegree_C_mul hn,natDegree_pow,h.degree,hd]

end J2.TwoForty.First
