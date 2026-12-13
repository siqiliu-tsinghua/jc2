module

public import J2.Light.Pair
public import J2.Coefficients.Translation
public import J2.Coefficients.Shift

/-! # The first two centered rows at a regular arc -/

@[expose] public section
noncomputable section
namespace J2.Light
open MvPolynomial

variable {K : Type*} [Field K] {P : Plane K} {m r n a : ℕ} {p : Polynomial K}

theorem peel (hp : Bound (axis 1) P (↑(m+1:ℕ))) :
    Bound (axis 1) (P-along (slice P (m+1))*y K^(m+1)) m := by
  have hb := hp.sub (((along_bound (slice P (m+1))).mul (bound_y_pow K (m+1))).mono
    (by rw [zero_add]))
  have hh := hb.drop_slice (by rw [slice_sub,slice_along_term,ite_eq_left rfl,sub_self])
  simpa using hh

theorem shift_lead (hp : Bound (axis 1) P (↑(m+1:ℕ))) (p : Polynomial K) :
    slice (translateY p P) m = slice P m+(m+1:Polynomial K)*p*slice P (m+1) := by
  have ht := (peel hp).translateY_top p
  have hh : slice ((y K+along p)^(m+1)) m = (m+1:Polynomial K)*p := by
    simpa only [moveY,map_neg,sub_neg_eq_add,neg_mul_neg] using slice_moveY_next (-p) m
  rw [translateY,map_sub,map_mul,subst_along,map_pow,subst_y,slice_sub,slice_along_mul,hh,
    slice_sub,slice_along_term,ite_eq_right (by omega)] at ht
  unfold translateY
  linear_combination ht

theorem shift_power (p : Polynomial K) (m : ℕ) :
    2*slice ((y K+along p)^(m+2)) m = (m+2:Polynomial K)*(m+1)*p^2 := by
  induction m with
  | zero =>
    have hy : slice (y K) 0 = 0 := by simpa using slice_y_pow (K := K) 1 0
    norm_num [pow_two,slice_mul,slice_add,hy,slice_along]
  | succ m ih =>
    have hh : slice ((y K+along p)^(m+2)) (m+1) = (m+2:Polynomial K)*p := by
      have h := slice_moveY_next (-p) (m+1)
      rw [moveY,map_neg,sub_neg_eq_add,neg_mul_neg] at h
      push_cast at h
      linear_combination h
    rw [pow_succ',add_mul,slice_add,slice_y_mul,slice_along_mul,hh]
    push_cast
    linear_combination ih

theorem shift_next (hp : Bound (axis 1) P (↑(m+2:ℕ))) (p : Polynomial K) :
    2*slice (translateY p P) m = 2*slice P m+2*(m+1:Polynomial K)*p*slice P (m+1)+
      (m+2:Polynomial K)*(m+1)*p^2*slice P (m+2) := by
  have ht := shift_lead (peel hp) p
  rw [translateY,map_sub,map_mul,subst_along,map_pow,subst_y,slice_sub,slice_along_mul,
    slice_sub,slice_along_term,ite_eq_right (by omega),slice_sub,slice_along_term,
    ite_eq_right (by omega)] at ht
  unfold translateY
  linear_combination 2*ht+slice P (m+2)*shift_power p m

theorem Deep.row {i j : ℕ} (h : Deep a n P) (hi : i+a*j ≤ n) :
    Polynomial.X^i ∣ slice P j := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro l hl
  rw [slice_coeff]
  by_contra hn
  have hv := h _ (mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right,← Nat.cast_mul] at hv
  omega

theorem variance (hp : Bound (axis 1) P r) (hr : 2 ≤ r)
    (hd : Deep a (r*a) (translateY p P)) :
    Polynomial.X^a ∣ slice P (r-1)+(r:Polynomial K)*p*slice P r ∧
    Polynomial.X^(2*a) ∣ 2*(r:Polynomial K)*slice P r*slice P (r-2)-
      ((r:Polynomial K)-1)*(slice P (r-1))^2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h₁ := hd.row (i := a) (j := m+1) (by nlinarith)
  have h₂ := hd.row (i := 2*a) (j := m) (by nlinarith)
  rw [shift_lead hp] at h₁
  have hh := shift_next hp p
  rw [Nat.add_sub_cancel,show m+2-1 = m+1 by omega]
  push_cast
  push_cast at h₁
  refine ⟨by convert h₁ using 2; ring,?_⟩
  have he : Polynomial.X^(2*a) ∣
      ((m:Polynomial K)+2)*slice P (m+2)*(2*slice (translateY p P) m)-
      (m+1:Polynomial K)*(slice P (m+1)+(m+1+1:Polynomial K)*p*slice P (m+2))^2 := by
    apply dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₂ _) _)
    rw [mul_comm 2,pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h₁ 2) _
  convert he using 1
  rw [hh]
  ring

end J2.Light
