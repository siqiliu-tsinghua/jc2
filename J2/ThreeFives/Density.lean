module

public import J2.ThreeFives.Rect

/-! # The exact spectral source before taking its three highest rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open MvPolynomial Cover TwoRoots

variable {K : Type*} [Field K] {P Q T U V : Plane K} {E F e r s i j : ℕ} {z t L d J : K}
    {a c : K} {n m : ℕ}

def start (a c : K) := C a*y K+C c*x K^2+x K^3

def density (a c d : K) := start a c*(start a c*y K+C d*x K^4)

theorem flipped (hrs : r+s = 7) (hp : Triangle U r) (hq : Triangle V s)
    (hj : jac U V = -C J*line a c*(line a c*x K+C d)) :
    localJac r s (flip 2 r U) (flip 2 s V) = -C J*density a c d := by
  have hb : Bound (flipDir 2) (y K*jac U V) 5 :=
    ((bound_y _ _).mul (hp.flip_bound.jac hq.flip_bound)).mono (by
      rw [flipDir,mixed_one,mixed_zero]
      omega)
  have ht := reindex_mixed hp.flip_bound hq.flip_bound
  rw [Int.cast_neg,Int.cast_one,neg_neg,one_mul,show (r:ℤ)+s+ -↑(2:ℕ) = 5 by omega] at ht
  change localJac r s (flip 2 r U) (flip 2 s V) = flip 2 5 (y K*jac U V) at ht
  rw [ht]
  apply inj K
  conv_lhs => rw [← at_self (embed K),at_flip hb _ (sx_ne K)]
  rw [map_mul,hj]
  simp only [map_mul,map_neg,map_add,map_pow,at_x,at_y,at_C,line,density,start,
    RingHom.comp_apply]
  have := sx_ne K
  field_simp
  ring

theorem Frame.source [CharZero K] (h : Frame P Q r s L d z t J) (hrs : r+s = 7) :
    localJac r s (flip 2 r (sector r d z t P)) (flip 2 s (sector s d z t Q)) =
      -C (J/3)*density (slope z) (offset z t) d :=
  flipped hrs (h.left.triangle h.zn) (h.right.triangle h.zn)
    (skew_jac _ _ (h.chart_jac hrs))

end J2.ThreeFives
