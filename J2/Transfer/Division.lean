module

public import J2.Transfer.Quadratic
public import J2.Moment.Bound

/-! # Monic division in the quadratic coordinate Y² − cX -/

@[expose] public section
noncomputable section
namespace J2.QuadraticChart
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V R : Plane K} {z c : K} {m n : ℕ}

def lift (c : K) := subst (y K) (delta c)

theorem express_lift [CharZero K] (hz : z ≠ 0) (hp : Bound (dir 2 1) P (↑(2*m:ℕ)))
    (hv : Bound (inward 1 1) (center z (reindex (dir 2 1) (↑(2*m:ℕ)) 1 P)) (-↑m)) :
    ∃ H, P = lift (z^2) H ∧ Bound (dir 1 1) H m := by
  obtain ⟨H,he,hh⟩ := express hz hp hv
  refine ⟨subst (y K) (x K) H,?_,(hh.subst (bound_y _ _) (bound_x _ _)).mono (by omega)⟩
  rw [lift,subst_subst,subst_y,subst_x,← he]

theorem lift_bound (c : K) (h : Bound (dir 1 1) R n) (hl : Low R m) :
    Bound (dir 2 1) (lift c R) ((n:ℤ)+m-1) := by
  have hb : Bound (dir 1 2) R ((n:ℤ)+m-1) := by
    intro d hd
    have := hl d hd
    rw [wt_axis] at this
    have hh := h d hd
    rw [wt_dir] at hh ⊢
    omega
  exact hb.subst (bound_y _ _) (delta_bound _)

theorem monic_of_lift (hq : Bound (dir 1 1) V m)
    (ht : (border (lift c V)).coeff (2*m) = 1) : MonicY V m := by
  have hp : Bound (dir 1 1) V ((m:ℤ)*1) := by simpa using hq
  have hv := hp.axis_of_level (by decide)
  let a := (border V).coeff m
  have hy : Low (V-C a*y K^m) m := by
    have hb : Bound (axis 1) (C a*y K^m) m := (bound_y_pow _ _).C_mul _
    apply (hv.sub hb).drop_slice
    rw [slice_sub,hp.slice_corner,slice_scale,slice_y_pow,ite_eq_left rfl,mul_one,sub_self]
  have hh : Bound (dir 1 1) (V-C a*y K^m) m :=
    hq.sub (((bound_y K _).pow m).C_mul a |>.mono (by simp))
  have hl := lift_bound c hh hy
  have he : (border (lift c (V-C a*y K^m))).coeff (2*m) = 0 := by
    by_contra hn
    rw [border_coeff] at hn
    have := hl _ (mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at this
    omega
  rw [map_sub (lift c),map_sub,Polynomial.coeff_sub,ht] at he
  have h₀ : border (lift c (C a*y K^m)) = Polynomial.C a*Polynomial.X^(2*m) := by
    simp [lift,delta,pow_mul]
  rw [h₀,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_self,mul_one,sub_eq_zero] at he
  exact ⟨hv,by rw [hp.slice_corner,← show 1 = (border V).coeff m from he,map_one]⟩

/-- The remainder has ordinary degree at most n and degree below m in the
quadratic variable. Its weight therefore drops to at most n + m − 1. -/
theorem divide (hq : Bound (dir 1 1) V m) (hm : 0 < m)
    (ht : (border (lift c V)).coeff (2*m) = 1) (hu : Bound (dir 1 1) U n) :
    ∃ T, Bound (dir 2 1) (lift c U-lift c V*T) ((n:ℤ)+m-1) := by
  obtain ⟨R,t⟩ := table (monic_of_lift hq ht) hm (show 0 < 1 by decide)
    (by simpa using hq) (n := n) (by simpa using hu)
  obtain ⟨L,_,he⟩ := t.div
  refine ⟨lift c L,?_⟩
  rw [he,map_add,map_mul,add_sub_cancel_left]
  exact lift_bound c (n := n) (by simpa using t.numerator) t.low

theorem approx_square (hp : Bound (dir 1 1) U 18) (hq : Bound (dir 1 1) V 30)
    (he : (border (lift c V)).coeff 60 = 1) :
    ∃ T, Bound (dir 2 1) (delta c*lift c U^2-lift c V*T) 66 := by
  have hu : Bound (dir 1 1) (y K*U^2) (↑(37:ℕ)) :=
    ((bound_y K _).mul (hp.pow 2)).mono (by decide)
  obtain ⟨T,ht⟩ := divide hq (by decide) he hu
  rw [map_mul,map_pow,show lift c (y K) = delta c from subst_y ..] at ht
  exact ⟨T,ht⟩

end J2.QuadraticChart
