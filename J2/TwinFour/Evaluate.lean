module

public import J2.TwinFour.Coordinates

/-! # Reading the reversed polynomial through the ramified and the unramified charts -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q T U V W A B L M N : Plane K}
    {a b s t c d e l p r J : K} {f g h G : K[X]} {i j k m n : ℕ}
    {σ τ : Plane K →+* RatPlane K}

namespace Atlas
variable (q : Atlas K)

def back (n : ℕ) (P : Plane K) := reindex (dir 1 1) n 1 P

theorem diag {P : Plane K} {n : ℕ} (hp : Bound ordinary P n) :
    Bound (dir 1 1) P n := by
  rwa [show dir 1 1 = ordinary by funext i;simp [dir,ordinary]]

theorem source [CharZero K] {w : K} (h : Mothers P Q f J w) :
    jac (back 36 P) (back 54 Q) = MvPolynomial.C J*x K^3 :=
  reverse_source (diag (n := 36) h.left_bound) (diag (n := 54) h.right_bound)
    (i := 85) h.equation (by decide)

def probe (m : ℕ) (U : Plane K) : Plane K →+* RatPlane K :=
  atPair (base K) (embed K (x K)^m)⁻¹
    (base K q.z*(embed K (x K)^m)⁻¹+base K q.l+embed K (x K)*embed K U)

theorem probe_C (m : ℕ) (U : Plane K) :
    (q.probe m U).comp MvPolynomial.C = base K :=
  RingHom.ext (at_C _ _ _)

theorem probe_u (m : ℕ) (U : Plane K) :
    q.probe m U q.u = embed K (x K)*embed K U := by
  simp only [probe,u,linear,map_sub,map_mul,at_x,at_y,at_C]
  ring

def outer (m : ℕ) (U : Plane K) :=
  MvPolynomial.C q.gap + x K^m*(MvPolynomial.C q.off+x K*U)

theorem probe_v (m : ℕ) (U : Plane K) :
    embed K (x K)^m*q.probe m U q.v = embed K (q.outer m U) := by
  have hn := sx_ne K
  simp only [probe,v,linear,map_sub,map_mul,at_x,at_y,at_C,outer,map_add,map_pow,gap,off,
    base,RingHom.comp_apply]
  field_simp
  ring

theorem outer_border (hm : 0 < m) (U : Plane K) :
    border (q.outer m U) = C q.gap := by simp [outer,hm.ne']

theorem probe_back (hp : Bound ordinary P n) (m : ℕ) (U : Plane K) :
    embed K (x K)^(m*n)*q.probe m U (back n P) =
      embed K (subst (x K) U (zoom (m+1) m (frame q.z q.l P))) := by
  have hn := sx_ne K
  rw [probe,back,at_reindex (diag hp) _ (inv_ne_zero (pow_ne_zero m hn)),dir_zero,dir_one,
    zpow_neg_one,inv_inv,zpow_natCast,inv_pow,pow_mul,← mul_assoc,mul_inv_cancel₀
      (pow_ne_zero n (pow_ne_zero m hn)),one_mul]
  rw [map_subst]
  change _ = atPair (base K) _ _ _
  simp only [zoom,frame,center,shiftY,at_subst,map_pow,at_x,map_mul,at_y,map_add,at_C,pow_one]
  congr 2
  field_simp
  ring

theorem probe_value (hp : Bound ordinary P n) (h : subst (x K) U
    (zoom (m+1) m (frame q.z q.l P)) = x K^i*T) (hi : m*n = i+j) :
    embed K (x K)^j*q.probe m U (back n P) = embed K T := by
  have he := q.probe_back hp m U
  rw [h,map_mul,map_pow,hi,pow_add,mul_assoc] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (sx_ne K)) he

end Atlas

end J2.TwinFour
