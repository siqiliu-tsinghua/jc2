module

public import J2.Local.Perturbed
public import J2.Cluster.Focus
public import J2.Local.Unpad

/-! # Positive changes of weights with a unit in the source -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V W H : Plane K} {a b k m l n r s d e D N c : ℕ}
    {z J : K} {E F R S : ℤ}

/-- Only the value of the source after removing the given power of x
is prescribed at the origin. -/
def UnitSource (E F : ℤ) (n : ℕ) (P Q : Plane K) :=
  ∃ W, localJac E F P Q = x K^n * W ∧ (border W).eval 0 ≠ 0

namespace UnitSource

theorem divides (h : UnitSource E F n P Q) : x K^n ∣ localJac E F P Q := by
  obtain ⟨W,hw,_⟩ := h
  exact ⟨_,hw⟩

theorem shift (h : UnitSource E F n P Q) (ha : 0 < a) (z : K) :
    UnitSource E F n (subst (x K) (shiftY a z) P) (subst (x K) (shiftY a z) Q) := by
  obtain ⟨W,hw,hn⟩ := h
  refine ⟨subst (x K) (shiftY a z) W,?_,by rwa [border_shear _ ha z]⟩
  rw [localJac_subst_y,hw,map_mul,map_pow,subst_x,
    show pderiv 1 (shiftY a z) = 1 by simp [shiftY,x,y],mul_one]

theorem shifts (h : UnitSource E F n P Q) (path : Shifts r s c k P Q U V) :
    UnitSource E F n U V := by
  induction path with
  | refl => exact h
  | push _ t _ _ _ ih => exact ih.shift t.ap _

/-- A unit contributes just its constant term after a positive change
of weights. The bracket at the next level has constant first column. -/
theorem reindex [CharZero K] (h : UnitSource E F n P Q)
    (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P R) (hq : Bound (inward a b) Q S)
    (he : R+S+a+b*n = (l:ℤ)) :
    ∃ (J : K) (W : Plane K), J ≠ 0 ∧
      localJac (b*E+R) (b*F+S)
        (J2.reindex (inward a b) R 1 P) (J2.reindex (inward a b) S 1 Q) =
        x K^l*W ∧ border W = Polynomial.C J := by
  obtain ⟨W,hw,hn⟩ := h
  have hb' : (b:K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  refine ⟨_,(b:Plane K)*zoom a b W,mul_ne_zero hb' hn,?_,?_⟩
  · have ht : Bound (inward a b) (x K^n) (R+S+a) := by
      apply ((bound_x K _).pow n).mono
      rw [inward_zero,mul_neg,mul_comm]
      omega
    have hx : J2.reindex (inward a b) (R+S+a) 1 (x K^n) = x K^l := by
      have hh := reindex_xy (inward a b) (R+S+a) n 0 (1:K)
      rw [inward_zero,Nat.cast_zero,zero_mul,add_zero,mul_neg,sub_neg_eq_add,
        mul_comm (n:ℤ),he,Int.toNat_natCast] at hh
      simpa using hh
    rw [reindex_inward hp hq,reindex_int_mul,hw,zoom_zero,
      ← add_zero (R+S+↑a),ht.reindex_mul (nonpos W a b),hx,Int.cast_natCast,mul_left_comm]
  rw [map_mul,map_natCast,zoom_border ha hb,map_mul,map_natCast]

end UnitSource

end J2
