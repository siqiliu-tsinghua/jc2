module

public import J2.Center

/-! # Relations at the right endpoint of a mixed face -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

/-- Normal of the segment with step (u,v). We use integers before
normalizing the slope. -/
def mixed (u v : ℤ) : Weight := blend (axis 1) (-axis 0) u v

@[simp] theorem mixed_zero (u v : ℤ) : mixed u v 0 = -v := by simp [mixed,blend,axis]
@[simp] theorem mixed_one (u v : ℤ) : mixed u v 1 = u := by simp [mixed,blend,axis]
theorem wt_mixed (u v : ℤ) (m : Exponent) :
    wt (mixed u v) m = u * m 1 - v * m 0 := by
  rw [mixed,wt_blend,wt_axis,wt_neg,wt_axis,mul_neg,sub_eq_add_neg]

variable {K : Type*} [Field K] {P Q : Plane K} {r s A B M : ℕ}
  {w z : Weight} {a b c d u v : ℤ}

theorem homogeneous_subface (h : IsWeightedHomogeneous w P a) (z : Weight) (b : ℤ) :
    IsWeightedHomogeneous w (face z b P) a :=
  fun _ hm => h (mem_support_iff.mp (mem_face_iff.mp (mem_support_iff.mpr hm)).1)

theorem Top.axis_one_nat (hp : Top (axis 1) P a) : ∃ j : ℕ, a = j := by
  obtain ⟨m,_,h⟩ := hp.realized
  exact ⟨m 1,(wt_axis 1 m).symm.trans h |>.symm⟩

theorem positive_mixed_y {m : Exponent} (hv : 0 < v)
    (hm : 0 < wt (mixed u v) m) : 0 < m 1 := by
  rw [wt_mixed] at hm
  have hh := mul_nonneg hv.le (Int.natCast_nonneg (m 0))
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at hm
  omega

variable [CharZero K]

/-- The two weights of two commuting homogeneous forms have zero determinant. -/
theorem commuting_det (hP : IsWeightedHomogeneous w P a)
    (hQ : IsWeightedHomogeneous w Q b) (hp : P ≠ 0) (hq : Q ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hj : jac P Q = 0)
    (hp' : Top z P c) (hq' : Top z Q d) :
    b*c = a*d := by
  have he : b.toNat • a = a.toNat • b := by
    simp only [nsmul_eq_mul,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb.le,mul_comm b]
  have hn : b.toNat • a ≠ 0 := by
    rw [nsmul_eq_mul,Int.toNat_of_nonneg hb.le]
    exact (mul_pos hb ha).ne'
  obtain ⟨k,hk,hpow⟩ := proportional_powers hP hQ hp hq hj he hn
  have ht := hq'.pow a.toNat
  rw [hpow] at ht
  have h₀ := ((hp'.pow b.toNat).C_mul hk).unique ht
  simpa only [Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb.le] using h₀

theorem eigen_endpoint_det (hp : IsWeightedHomogeneous w P a)
    (hq : IsWeightedHomogeneous w Q b) (ha : 0 < a) (hb : 0 < b) (hj : jac P Q = P)
    (hp' : Top z P c) (hq' : Top z Q d) (hgap : z 0+z 1 < d) :
    b*c = a*d := by
  have he : jac (face z c P) (face z d Q) = 0 := by
    rw [← hp'.bound.face_jac hq'.bound,hj]
    exact hp'.bound.face_zero (by omega)
  exact commuting_det (homogeneous_subface hp _ _) (homogeneous_subface hq _ _)
    hp'.ne hq'.ne ha hb he (top_of_homogeneous (homogeneous_face _ _ _) hp'.ne)
      (top_of_homogeneous (homogeneous_face _ _ _) hq'.ne)

theorem mixed_aux_height (hv : 0 < v) (hu : v < u)
    (hP : IsWeightedHomogeneous (mixed u v) P a) (hw : Wide P)
    (hQ : IsWeightedHomogeneous (mixed u v) Q (u-v)) (hj : jac P Q = P)
    (ht : Top (axis 1) Q b) : 1 < b := by
  by_contra! hb
  have hmono : MonoAt Q 1 1 := by
    apply monoAt_of_unique ht.nonzero
    intro m hm
    have he := wt_eq_of_mem hQ hm
    have hpos := positive_mixed_y hv (he.symm ▸ sub_pos.mpr hu : 0 < wt (mixed u v) m)
    have hy := ht.bound m hm
    rw [wt_axis] at hy
    have he' : m 1 = 1 := by omega
    rw [wt_mixed,he',Nat.cast_one,mul_one] at he
    have hx : (m 0 : ℤ) = 1 := by
      apply mul_left_cancel₀ hv.ne'
      omega
    exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right,he'])
  obtain ⟨c,_,rfl⟩ := hmono
  simp only [pow_one] at hj
  exact hw.not_xy hP (by rw [mixed_zero,mixed_one]; omega) hj

/-- Read off the right endpoint (i,j) of the auxiliary form. -/
theorem mixed_endpoint (hv : 0 < v) (hu : v < u)
    (hP : IsWeightedHomogeneous (mixed u v) P a) (ha : 0 < a) (hw : Wide P)
    (hp : Top (axis 1) P b) (hx : HasAux (mixed u v) P) :
    ∃ i j : ℕ, 2 ≤ j ∧ u*(j:ℤ) - v*i = u-v ∧ (u-v)*b = a*j := by
  obtain ⟨Q,hQ,hj⟩ := hx
  rw [mixed_zero,mixed_one,neg_add_eq_sub] at hQ
  have hn := nonzero_of_jac_ne (show jac P Q ≠ 0 by rw [hj]; exact hw.ne)
  obtain ⟨d,hd⟩ := top_exists (axis 1) hn
  have hgt := mixed_aux_height hv hu hP hw hQ hj hd
  have he := eigen_endpoint_det hP hQ ha (sub_pos.mpr hu) hj hp hd (by simpa [axis] using hgt)
  obtain ⟨m,hm,hmd⟩ := hd.realized
  have hme := wt_eq_of_mem hQ hm
  rw [wt_mixed] at hme
  rw [wt_axis] at hmd
  exact ⟨m 0,m 1,by omega,hme,by rw [hmd,he]⟩

end J2
