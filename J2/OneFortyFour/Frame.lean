module

public import J2.OneFortyFour.Transfer
public import J2.OneTwentySix.Boundary
public import J2.Check.Local

/-! # Two polynomial rows of degrees two and three with linear source -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.OneFortyFour
open TwoRoots

variable {K : Type*} [Field K] {P Q W : Plane K} {e i j : ℕ} {J a b t u : K}

structure Frame (P Q : Plane K) : Prop where
  fst : Window 2 P
  snd : Window 3 Q
  equation : ∃ (J : K) (W : Plane K), J ≠ 0 ∧ Bound (axis 1) W 0 ∧
    localJac 2 3 P Q = C J*y K+W

theorem Window.vanish (h : Window e P) (hi : e < i ∨ 2*e+i < j) :
    entry P i j = 0 := by
  by_contra hn
  have hh := h.left _ (mem_support_iff.mpr hn)
  have ht := h.right _ (mem_support_iff.mpr hn)
  rw [wt_axis,idx_left] at hh
  rw [wt_mixed,idx_left,idx_right] at ht
  omega

theorem Frame.source (h : Frame P Q) (i j : ℕ) (hj : 1 < j)
    (hi : i ≠ 0 ∨ j ≠ 2) : entry (y K*localJac 2 3 P Q) i j = 0 := by
  obtain ⟨J,W,_,hw,he⟩ := h.equation
  have hz : entry (y K*W) i j = 0 := by
    by_contra hn
    have ht := ((bound_y K _).mul hw) _ (mem_support_iff.mpr hn)
    rw [wt_axis,idx_right] at ht
    simp at ht; omega
  rw [he,mul_add,entry_add,hz,add_zero,
    show y K*(C J*y K) = C J*(x K^0*y K^2) by ring,
    entry_monomial,ite_eq_right (by omega)]

theorem frame [CharZero K] [IsAlgClosed K] {H : Plane K} {z : K}
    (h : Branch P Q H z 48 2 3 36 12 4 1 12 3 9) :
    ∃ T S, @Frame K _ T S := by
  obtain ⟨T,S,u,L,a,c,J,hp,hq,hj,he⟩ := reduce h
  let W : Plane K := C J*(C u*x K-C L*x K^2+C (a*c)*x K^3+C a*x K^4)
  refine ⟨T,S,hp,hq,J,W,hj,?_,?_⟩
  · have hv (n : ℕ) (b : K) : Bound (axis 1) (C b*x K^n) 0 :=
      (((bound_x _ _).pow n).C_mul b).mono (by simp [axis])
    exact ((((show Bound (axis 1) (C u*x K) 0 by simpa using hv 1 u).sub
      (hv 2 L)).add (hv 3 _)).add (hv 4 _)).C_mul _
  · rw [he,target_eq]; unfold W; ring

theorem Window.scale (h : Window e P) (ht : t ≠ 0) (hu : u ≠ 0) (ha : a ≠ 0) :
    Window e (dilate t u a P) := by
  refine ⟨h.left.dilate _ _ _,h.right.dilate _ _ _,?_,?_,?_⟩
  · rw [entry_dilate,h.zero,mul_zero]
  · rw [entry_dilate]; exact mul_ne_zero (mul_ne_zero ha (mul_ne_zero (pow_ne_zero _ ht)
      (pow_ne_zero _ hu))) h.low
  · rw [entry_dilate]; exact mul_ne_zero (mul_ne_zero ha (mul_ne_zero (pow_ne_zero _ ht)
      (pow_ne_zero _ hu))) h.high

theorem local_dilate (P Q : Plane K) (t u a b : K) :
    localJac 2 3 (dilate t u a P) (dilate t u b Q) =
      C (a*b*u)*subst (C t*x K) (C u*y K) (localJac 2 3 P Q) := by
  rw [dilate,dilate,localJac_scale]
  simp [localJac,radial,pderiv_subst,x,y,map_ofNat]
  ring

theorem Frame.scale (h : Frame P Q) (ht : t ≠ 0) (hu : u ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Frame (dilate t u a P) (dilate t u b Q) := by
  obtain ⟨J,W,hj,hw,he⟩ := h.equation
  refine ⟨h.fst.scale ht hu ha,h.snd.scale ht hu hb,a*b*u*J*u,dilate t u (a*b*u) W,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hu) hj) hu,hw.dilate _ _ _,?_⟩
  rw [local_dilate,he,map_add,map_mul (subst _ _),subst_C,subst_y]
  simp only [dilate,map_mul]
  ring

end J2.OneFortyFour
