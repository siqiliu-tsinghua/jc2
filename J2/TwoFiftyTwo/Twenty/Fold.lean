module

public import J2.TwoFiftyTwo.Twenty.Source
public import J2.TwoTen.Ten.HeavyFace
public import J2.Light.Pair

/-! # The heavy root and the shifted order-four block in the folded table -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open MvPolynomial Residue Cluster
open TwoTen.Ten (Box chart back move middle square_border pull_weight)

variable {K : Type*} [Field K] {P Q : Plane K} {E r : ℕ} {δ b z : K}
  {f L : Polynomial K}

theorem zero_bound (h : Box P E r δ) :
    Light.Deep 2 r (move (-δ) (back r (chart E δ P))) := by
  rw [h.reverse_chart,move,move,subst_subst,subst_x,shiftY,shiftY,map_add,subst_y,
    map_mul,subst_C,map_pow,subst_x,map_neg,neg_mul,neg_add_cancel_right,subst_id]
  intro m hm
  obtain ⟨d,hd,rfl⟩ := reindex_hit hm
  obtain ⟨t,_,h₁,h₂⟩ := h.middle_hit hd
  rw [wt_inward,idx_left,idx_right,wt_ordinary,degree_pair]
  omega

def column (z : K) (L : Polynomial K) :=
  Polynomial.C (z^4)*Polynomial.X^2*L

theorem heavy_top {s : ℕ} (h : Box P E r δ) (he : E = 12*s) (hr : r = 4*s)
    (ho : Orbits f L 2 0)
    (hp : border (focus 1 2 (2*E-r) P) = (Polynomial.C (z^4)*f)^s) :
    border (back r (chart E δ P)) = (column z L)^s := by
  apply Polynomial.expand_injective (by decide : 0 < 2)
  rw [← square_border δ,h.heavy (by omega),map_mul,map_pow,border_y,hp,hr,
    pow_mul,← mul_pow,ho.split,pow_zero,one_mul,column]
  simp only [map_pow (Polynomial.expand K 2),map_mul,Polynomial.expand_X,Polynomial.expand_C]
  ring

variable [CharZero K]

theorem ramified_bound {L : ℤ} (hb : b ≠ 0)
    (h : Bound (inward 1 2)
      (center b (subst (x K*y K) (y K^2-C δ*(x K*y K)) P)) L) :
    Bound (inward 1 2) (center (b^2) P) L := by
  let w := inward 1 2
  let U := x K*(y K+C b)
  let V := C (2*b)*y K+(y K^2-C δ*U)
  have hx := bound_x K w
  have hy := bound_y K w
  have hu : Bound w U (-2) :=
    hx.mul ((hy.mono (by decide)).add (bound_C w b))
  have hu' : face w (-2) U = C b*x K := by
    rw [show U = x K*y K+x K*C b by dsimp [U]; ring,map_add,
      (hx.mul hy).face_zero (by decide),zero_add,mul_comm,face_C_mul]
    exact congrArg (C b*·) (isWeightedHomogeneous_X K w 0).weightedHomogeneousComponent_same
  have ht : Bound w (y K^2-C δ*U) (-2) :=
    (hy.pow 2).sub ((hu.C_mul _).mono (by decide))
  have hv : Bound w V (-1) := (hy.C_mul _).add (ht.mono (by decide))
  have hv' : face w (-1) V = C (2*b)*y K := by
    rw [show V = _ from rfl,map_add,ht.face_zero (by decide),add_zero,face_C_mul]
    exact congrArg (C (2*b)*·) (isWeightedHomogeneous_X K w 1).weightedHomogeneousComponent_same
  apply pull_weight hb (mul_ne_zero (by norm_num) hb) hu hv hu' hv'
  rw [center,subst_subst,subst_x,map_add,subst_y,subst_C]
  rw [center,subst_subst,map_mul,subst_x,subst_y,map_sub,map_pow,subst_y,map_mul,map_mul,
    subst_C,subst_x,subst_y] at h
  rw [show V+C (b^2) = (y K+C b)^2-C δ*(x K*(y K+C b)) by
    simp only [V,U,map_pow,map_mul,map_ofNat]; ring]
  exact h

theorem heavy_bound (h : Box P E r δ) (hr : r ≤ 2*E) (hb : b ≠ 0)
    {L : ℤ} (hp : Bound (inward 1 2) (center b (focus 1 2 (2*E-r) P)) L) :
    Bound (inward 1 2) (center (b^2) (back r (chart E δ P))) L := by
  apply ramified_bound (δ := δ) hb
  rw [h.heavy hr,map_mul]
  exact ((nonpos (center b (y K ^ r)) 1 2).mul hp).mono (by omega)

end J2.TwoFiftyTwo.Twenty
