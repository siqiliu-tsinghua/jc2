module

public import J2.TwoRoots.Coordinates

/-! # Composing the two changes of charts in the fraction field -/

@[expose] public section
noncomputable section
namespace J2.TwoRoots
open MvPolynomial

variable {K : Type*} [Field K] {E e : ℕ} {P F R U : Plane K}

def rev (E : ℕ) (F : Plane K) := reindex (dir 1 1) E 1 F

namespace Coords
variable (s : Coords K)

def pulled (E : ℕ) (P : Plane K) :=
  subst (x K) (y K+s.shift) (reindex (mixed 4 1) E 1 P)

def first := x K+C s.t*y K+C s.c
def second := C (-s.a)*x K
def tilt := subst s.first s.second

def last := y K+C s.u*x K-C s.L*x K^2
def finish (e : ℕ) (U : Plane K) :=
  subst (x K) s.last (reindex (mixed 3 1) e 1 U)

abbrev w := embed K s.W / embed K (x K)

theorem wn : s.w ≠ 0 :=
  div_ne_zero ((map_ne_zero_iff _ (inj K)).mpr s.W_ne) (sx_ne K)

theorem first_at :
    atPair (base K) s.w (embed K s.Y) s.first = (embed K (x K))⁻¹ := by
  rw [first,map_add,map_add,map_mul,at_x,at_C,at_y,at_C,w,W,slope]
  simp only [map_sub,map_one,map_mul,map_add,base,RingHom.comp_apply]
  have := sx_ne K
  field_simp
  ring

theorem last_at :
    (s.w^(-(3:ℤ)))*atPair (base K) s.w (embed K s.V) s.last = embed K s.Y := by
  rw [last,map_sub,map_add,map_mul,map_mul,map_pow,at_y,at_C,at_C,at_x,zpow_neg]
  have hw := s.wn
  norm_num
  apply mul_left_cancel₀ (pow_ne_zero 3 hw)
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ hw)]
  unfold w
  have := sx_ne K
  field_simp
  have h := congrArg (embed K) s.V_eq
  simp only [map_pow,map_mul,map_add,map_sub] at h
  linear_combination h

theorem at_along (p : Polynomial K) (b : RatPlane K) :
    atPair (base K) (embed K (x K)) b (along p) = embed K (along p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial i c => simp [← Polynomial.C_mul_X_pow_eq_monomial,base]

theorem pulled_at (h : Bound (mixed 4 1) P E) :
    atPair (base K) (embed K (x K)) (embed K (-C s.a*s.W)) (s.pulled E P) =
      embed K (x K)^E*embed K P := by
  rw [pulled,at_subst,at_x,map_add (atPair _ _ _),at_y]
  have hs : atPair (base K) (embed K (x K)) (embed K (-C s.a*s.W)) s.shift =
      embed K s.shift := by
    simp only [shift,map_sub,map_add,map_mul,map_pow,at_C,at_x,at_along,base,RingHom.comp_apply]
  rw [hs,← map_add,s.shift_eq,at_reindex h _ (sx_ne K),mixed_zero,mixed_one,
    neg_neg,zpow_one,zpow_natCast,map_mul,map_pow,zpow_neg]
  norm_num
  rw [base,at_self]

theorem rev_at (h : Bound (mixed 4 1) P E) (hf : F = s.pulled E P)
    (hr : Bound (dir 1 1) F E) :
    atPair (base K) (embed K (x K))⁻¹ (base K (-s.a)*s.w) (rev E F) = embed K P := by
  rw [rev,at_reindex hr _ (inv_ne_zero (sx_ne K)),dir_zero,dir_one,zpow_neg_one,inv_inv,
    zpow_natCast,inv_pow]
  have he : embed K (x K)*(base K (-s.a)*s.w) = embed K (-C s.a*s.W) := by
    simp only [w,base,RingHom.comp_apply,map_neg,map_mul]
    have := sx_ne K
    field_simp
  rw [he,hf,s.pulled_at h,inv_mul_cancel_left₀ (pow_ne_zero _ (sx_ne K))]

theorem returns (h : Bound (mixed 4 1) P E) (hf : F = s.pulled E P)
    (hr : Bound (dir 1 1) F E) (hu : Bound (mixed 3 1) (s.tilt (rev E F)) e) :
    Returns e (s.finish e (s.tilt (rev E F))) P s.W s.V := by
  change atPair (base K) s.w (embed K s.V) _ = s.w^e*embed K P
  rw [finish,at_subst,at_x,at_reindex hu _ s.wn,mixed_zero,mixed_one,
    neg_neg,zpow_one,zpow_natCast,s.last_at,tilt,at_subst,s.first_at,
    second,map_mul,at_C,at_x,s.rev_at h hf hr]

end Coords
end J2.TwoRoots
