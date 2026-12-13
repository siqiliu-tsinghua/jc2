module

public import J2.TwoTen.Ten.LightFace
public import J2.Transfer.Swap

/-! # Recovering the ramified positive chart from the finite polynomial table -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open MvPolynomial Residue Cluster

variable {K : Type*} [Field K] {P Q : Plane K} {E r : ℕ} {δ : K}

theorem back_unpad (h : Bound (inward 1 1) Q (-↑E)) (r : ℕ) :
    back r (reindex (inward 1 1) (-↑E) 1 Q) =
      reindex ordinary (E+(r:ℤ)) 1 Q := by
  rw [Q.as_sum,back,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have ht := h d hd
  rw [wt_inward] at ht
  rw [reindex_monomial,reindex_monomial,reindex_monomial,wt_inward,
    wt_ordinary,degree_pair,wt_axis,idx_left,idx_right]
  congr 3
  omega

theorem back_center {L : ℤ} (h : Bound ordinary P L) (δ : K) :
    reindex ordinary L 1 (center δ P) = move δ (reindex ordinary L 1 P) := by
  have hx : reindex ordinary (ordinary 0) 1 (x K) = 1 := by
    rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp [ordinary,wt_pair]
  have hy : reindex ordinary (ordinary 1) 1 (y K) = y K := by
    rw [show y K = monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term]
    simp [ordinary,wt_pair,monomial_pair]
  rw [center,h.reindex_subst (bound_x K ordinary) (bound_center (by decide) δ) hx,
    map_add,hy,reindex_C]
  simp [ordinary,move,shiftY]

namespace Box
variable (h : Box P E r δ)
include h

theorem reverse_chart :
    back r (chart E δ P) = move δ (reindex ordinary (E+(r:ℤ)) 1 (middle E P)) := by
  rw [chart,back_unpad h.low,back_center h.high]

theorem recover (hr : r ≤ 2*E) :
    subst (x K*y K) (y K^2) (reindex ordinary (E+(r:ℤ)) 1 (middle E P)) =
      y K^r * focus 1 2 (2*E-r) P := by
  rw [P.as_sum,middle,back,focus,map_sum,map_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hv := h.side d hd
  have hb := h.degree d hd
  have hi := h.inner d hd
  rw [wt_inward] at hi
  rw [wt_dir] at hb
  rw [wt_axis] at hv
  rw [reindex_monomial,reindex_monomial,reindex_term,reindex_term,wt_ordinary,degree_pair,
    idx_left,idx_right,wt_mixed,idx_left,idx_right,wt_axis,wt_inward,
    map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,mul_pow,← pow_mul,
    mul_assoc (x K^_),← pow_add,mul_left_comm (y K^r),mul_left_comm (y K^r),← pow_add]
  congr 3 <;> omega

theorem heavy (hr : r ≤ 2*E) :
    subst (x K*y K) (y K^2-C δ*(x K*y K)) (back r (chart E δ P)) =
      y K^r*focus 1 2 (2*E-r) P := by
  rw [h.reverse_chart,move,subst_subst,subst_x,shiftY,map_add,map_mul,map_pow,
    subst_C,subst_x,subst_y,pow_one,sub_add_cancel,h.recover hr]

end Box

theorem pull_weight {U V : Plane K} {w : Weight} {e : ℤ} {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h₁ : Bound w U (w 0)) (h₂ : Bound w V (w 1))
    (h₃ : face w (w 0) U = C u*x K) (h₄ : face w (w 1) V = C v*y K)
    (h : Bound w (subst U V P) e) : Bound w P e := by
  by_cases hp : P = 0
  · rw [hp]; exact bound_zero _ _
  obtain ⟨s,hs⟩ := top_exists w hp
  apply hs.bound.mono
  by_contra! hn
  have he := h.face_zero hn
  rw [hs.bound.face_subst h₁ h₂,h₃,h₄] at he
  have hh := congrArg (subst (C u⁻¹*x K) (C v⁻¹*y K)) he
  rw [subst_subst,map_mul,map_mul,subst_C,subst_C,subst_x,subst_y,← mul_assoc,← mul_assoc,
    ← map_mul,← map_mul,mul_inv_cancel₀ hu,mul_inv_cancel₀ hv,map_one,one_mul,one_mul,
    subst_id,map_zero] at hh
  exact hs.ne hh

variable [CharZero K] {b : K}

theorem ramified_bound {L : ℤ} (hb : b ≠ 0)
    (h : Bound (inward 1 3)
      (center b (subst (x K*y K) (y K^2-C δ*(x K*y K)) P)) L) :
    Bound (inward 1 3) (center (b^2) P) L := by
  let w := inward 1 3
  let U := x K*(y K+C b)
  let V := C (2*b)*y K+(y K^2-C δ*U)
  have hx := bound_x K w
  have hy := bound_y K w
  have hu : Bound w U (-3) :=
    hx.mul ((hy.mono (by decide)).add (bound_C w b))
  have hu' : face w (-3) U = C b*x K := by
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

theorem Box.heavy_bound (h : Box P E r δ) (hr : r ≤ 2*E) (hb : b ≠ 0)
    {L : ℤ} (hp : Bound (inward 1 3) (center b (focus 1 2 (2*E-r) P)) L) :
    Bound (inward 1 3) (center (b^2) (back r (chart E δ P))) L := by
  apply ramified_bound (δ := δ) hb
  rw [h.heavy hr,map_mul]
  exact ((nonpos (center b (y K ^ r)) 1 3).mul hp).mono (by omega)

omit [CharZero K] in
theorem square_border (δ : K) (P : Plane K) :
    border (subst (x K*y K) (y K^2-C δ*(x K*y K)) P) =
      Polynomial.expand K 2 (border P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i ih =>
    rw [map_mul,map_mul,ih,map_mul,map_mul]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl <;> simp [x,y,border]

omit [CharZero K] in
theorem Box.heavy_top {z : K} {s : ℕ} (h : Box P E r δ) (he : E = 6*s) (hr : r = 2*s)
    (hp : border (focus 1 2 (2*E-r) P) = (pair z b)^s) :
    border (back r (chart E δ P)) =
      (Polynomial.C (z^2)*Polynomial.X*(Polynomial.X-Polynomial.C (b^2))^5)^s := by
  apply Polynomial.expand_injective (by decide : 0 < 2)
  rw [← square_border δ,h.heavy (by omega),map_mul,map_pow,border_y,hp,hr,
    pow_mul,← mul_pow,pair]
  simp only [map_pow (Polynomial.expand K 2),map_mul,map_sub,Polynomial.expand_X,Polynomial.expand_C]
  rw [show (Polynomial.X-Polynomial.C b)*(Polynomial.X+Polynomial.C b) =
      Polynomial.X^2-Polynomial.C (b^2) by rw [map_pow]; ring]
  ring

end J2.TwoTen.Ten
