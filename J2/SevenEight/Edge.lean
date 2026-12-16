module

public import J2.SevenEight.Small
public import J2.TwoSeven.Affine

/-! # The lower quadratic edge after the common shift -/

@[expose] public section
noncomputable section
namespace J2.SevenEight
open MvPolynomial Residue IntegralAxis TwoRoots

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}
    {u v w d r s : K}

open TwoSeven (trim trim_zero)

theorem Small.face (h : Small e u v w P) (he : 7 ≤ e) :
    Bound (inward 2 1) P (-4) ∧
    J2.face (inward 2 1) (-4) P = C (entry P 0 2)*(y K-C u*x K^2)^2 := by
  let U := subst (x K) (y K+along (bend u v w)) P
  have hl (m : Exponent) (hm : m ∈ U.support) : e ≤ m 0+4*m 1 := by
    by_contra! hb
    have := h.low (m 0) (m 1) hb
    rw [entry,idx_eta] at this
    exact mem_support_iff.mp hm this
  have hu : Bound (inward 2 1) U (-4) := by
    intro m hm
    have := hl m hm
    rw [wt_inward]; omega
  have hf : J2.face (inward 2 1) (-4) U = C (entry U 0 2)*y K^2 := by
    have hd := monomial_pair (idx 0 2) (entry U 0 2)
    rw [idx_left,idx_right,pow_zero,one_mul] at hd
    rw [← hd]
    ext m
    rw [coeff_face,coeff_monomial]
    by_cases hz : idx 0 2 = m
    · subst m
      rw [ite_eq_left (by simp [wt_inward]),ite_eq_left rfl]; rfl
    rw [ite_eq_right hz]
    split
    · rename_i hm
      by_contra! hn
      have := hl m (mem_support_iff.mpr hn)
      rw [wt_inward] at hm
      exact hz (exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega))
    rfl
  have hx : Bound (inward 2 1) (x K) (-1) := bound_x K _
  have hy : Bound (inward 2 1) (y K) (-2) := bound_y K _
  have hv := ((hx.pow 3).C_mul v).mono (by decide : (↑(3:ℕ):ℤ)*(-1) ≤ -3)
  have hw := ((hx.pow 4).C_mul w).mono (by decide : (↑(4:ℕ):ℤ)*(-1) ≤ -3)
  have hz : moveY (bend u v w) =
      y K-C u*x K^2-(C v*x K^3+C w*x K^4) := by
    simp only [moveY,bend,map_add,map_mul,map_pow,along_C,along_X]; ring
  have hb : Bound (inward 2 1) (moveY (bend u v w)) (-2) := by
    rw [hz]
    exact (hy.sub ((hx.pow 2).C_mul u)).sub ((hv.add hw).mono (by decide))
  have hm : subst (x K) (moveY (bend u v w)) U = P := by
    unfold U
    rw [subst_subst,subst_x,map_add,subst_y,subst_along,moveY,
      sub_add_cancel,subst_id]
  have h₁ : J2.face (inward 2 1) (-2) (moveY (bend u v w)) = y K-C u*x K^2 := by
    have ht : IsWeightedHomogeneous (inward 2 1) (y K) (-2) := isWeightedHomogeneous_X K _ _
    have hk : IsWeightedHomogeneous (inward 2 1) (x K^2) (-2) :=
      (isWeightedHomogeneous_X K (inward 2 1) 0).pow 2
    rw [hz,map_sub,map_sub,ht.weightedHomogeneousComponent_same,face_C_mul,
      hk.weightedHomogeneousComponent_same,(hv.add hw).face_zero (by decide),sub_zero]
  have h₂ : entry U 0 2 = entry P 0 2 := by
    rw [entry,entry,← border_coeff,← border_coeff]
    simp [U,border_subst,bend]
  refine ⟨hm ▸ hu.subst hx hb,?_⟩
  have ht := hu.face_subst hx hb
  rw [hm,inward_one,h₁,hf,map_mul,map_pow,subst_y,subst_C,h₂] at ht
  exact ht

theorem Small.boundary (h : Small 7 u v w P) :
    entry P 2 1 = -2*entry P 0 2*u ∧ entry P 4 0 = entry P 0 2*u^2 := by
  have he := (h.face (by decide)).2
  rw [show C (entry P 0 2)*(y K-C u*x K^2)^2 =
    C (entry P 0 2)*(x K^0*y K^2)+C (-2*entry P 0 2*u)*(x K^2*y K^1)+
    C (entry P 0 2*u^2)*(x K^4*y K^0) by simp only [map_mul,map_pow,map_neg,map_ofNat]; ring] at he
  constructor
  · rw [← entry_face (w := inward 2 1) (a := -4) (by simp [wt_inward]),he]
    simp only [entry_add,entry_monomial]; norm_num
  rw [← entry_face (w := inward 2 1) (a := -4) (by simp [wt_inward]),he]
  simp only [entry_add,entry_monomial]; norm_num

structure Wing (e : ℕ) (P : Plane K) : Prop where
  degree : Bound ordinary P e
  top : entry P 0 e = 1
  low : ∀ i j, i+2*j < 4 → entry P i j = 0
  clean : entry P e 0 = 0

theorem Small.wing (h : Small e u v w P) (he : 7 ≤ e) : Wing e (trim e P) := by
  refine ⟨h.degree.sub ((((bound_x K ordinary).pow e).C_mul _).mono (by simp [ordinary])),
    ?_,?_,trim_zero ..⟩
  · rw [TwoSeven.trim,entry_sub,entry_scale,entry_x,ite_eq_right (by omega),mul_zero,sub_zero,
      ← slice_coeff,h.monic.top,Polynomial.coeff_one,ite_eq_left rfl]
  intro i j hl
  rw [TwoSeven.trim,entry_sub,entry_scale,entry_x,ite_eq_right (by omega),mul_zero,sub_zero]
  by_contra hh
  have := (h.face he).1 _ (mem_support_iff.mpr hh)
  rw [wt_inward,idx_left,idx_right] at this
  omega

structure Frame (P Q : Plane K) (a u v w b c t : K) : Prop where
  left : Wing 7 P
  right : Wing 8 Q
  shear : entry Q 1 7 = 0
  mid : entry P 2 1 = -2*entry P 0 2*u
  base : entry P 4 0 = entry P 0 2*u^2
  eqn : localJac 7 8 P Q = source a b c t (moveY (bend u v w))

theorem frame [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 40 7 8 30 10 10 3 10 7 3) :
    ∃ U V : Plane K, ∃ a u v w b c t : K, Frame U V a u v w b c t ∧ a ≠ 0 ∧ t ≠ 0 := by
  obtain ⟨U,V,a,b,c,t,u,v,w,hp,hq,hs,ha,ht,hj⟩ := reduction h
  refine ⟨_,_,a,u,v,w,b,c,t,⟨hp.wing (by decide),hq.wing (by decide),?_,?_,?_,?_⟩,ha,ht⟩
  · simp [TwoSeven.trim,entry_sub,entry_scale,entry_x,hs]
  · simpa [TwoSeven.trim,entry_sub,entry_scale,entry_x] using hp.boundary.1
  · simpa [TwoSeven.trim,entry_sub,entry_scale,entry_x] using hp.boundary.2
  rw [← hj]
  simp [TwoSeven.trim,localJac,radial,x]
  ring

end J2.SevenEight
