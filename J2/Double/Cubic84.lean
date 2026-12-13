module

public import J2.Double.Cubic84Rows

/-! # The linear source on the cubic table

The fourth and third rows force polynomial divisibility. The first
row then makes U³t a monomial. After the split condition rules out
t(0) = 0, the constant row bounds the degree of A.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Double.Cubic

variable {K : Type*} [Field K] [CharZero K] {J : K}
  {A B U V W D R t G : Polynomial K}

theorem product30 (hj : J ≠ 0) (he : C J*X^30 = -3*(U^3*t)) :
    U ≠ 0 ∧ t ≠ 0 ∧ U.natDegree ≤ 10 ∧ X^30 ∣ U^3*t := by
  have h₁ := mul_ne_zero (C_ne_zero.mpr hj) (pow_ne_zero 30 (X_ne_zero (R := K)))
  rw [he] at h₁
  have hn := right_ne_zero_of_mul h₁
  have hu := left_ne_zero_of_mul hn
  have ht := right_ne_zero_of_mul hn
  have hd := congrArg natDegree he
  rw [natDegree_C_mul hj,natDegree_X_pow,neg_mul,natDegree_neg,
    ← map_ofNat (C : K →+* Polynomial K),natDegree_C_mul (by norm_num),
    natDegree_mul hu ht,natDegree_pow] at hd
  have hv : U^3*t = C (-3:K)⁻¹*(C J*X^30) := by
    rw [he,← map_ofNat (C : K →+* Polynomial K),← map_neg,← mul_assoc,← map_mul,
      inv_mul_cancel₀ (by norm_num),map_one,one_mul]
  exact ⟨fun h => hu (by rw [h,zero_pow (by decide : 3 ≠ 0)]),ht,by omega,
    hv.symm ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩

theorem degenerate84 (hu : U ≠ 0) (hl : U.natDegree ≤ 10) (h₀ : U.eval 0 = 0)
    (h : eulerOp 28 1 (U^3-3*R) = 0) (ht : t.eval 0 = 0)
    (he : t^3+A*t+B = 0) (hr : 4*R = (U*(A+3*t^2))^2) :
    A.eval 0 = 0 ∧ B.eval 0 = 0 := by
  have hd : X^28 ∣ U^2*(4*U-3*(A+3*t^2)^2) := by
    rw [show U^2*(4*U-3*(A+3*t^2)^2) = 4*(U^3-3*R) by linear_combination 3*hr]
    exact dvd_mul_of_dvd_right (euler_dvd h (dvd_zero _) (by intro i hi; omega)) _
  have hz := xt_cancel (pow_ne_zero 2 hu) hd (by rw [natDegree_pow]; omega)
  have hh := congrArg (eval 0) he
  simp [ht,h₀] at hz hh
  exact ⟨hz,hh⟩

theorem forced10 (hj : J ≠ 0) (he : C J*X^30 = -3*(U^3*t)) (ht : t.eval 0 ≠ 0) :
    U.natDegree = 10 ∧ X*derivative U = 10*U ∧ t.natDegree = 0 := by
  obtain ⟨hu,ht',hl,hd⟩ := product30 hj he
  have hv := xt_mul (pow_ne_zero 3 hu) ht' hd
  rw [xt_zero ht,add_zero,trailing_pow _ hu] at hv
  have := natTrailingDegree_le_natDegree U
  have hd' : U.natDegree = 10 := by omega
  have hu' := polynomial_single_of_bounds (by omega : 10 ≤ U.natTrailingDegree) hd'.le
  refine ⟨hd',?_,?_⟩
  · conv_lhs => rw [hu',derivative_C_mul,derivative_X_pow]
    conv_rhs => rw [hu']
    norm_num [map_ofNat]; ring
  · have he' := congrArg natDegree he
    rw [natDegree_C_mul hj,natDegree_X_pow,neg_mul,natDegree_neg,
      ← map_ofNat (C : K →+* Polynomial K),natDegree_C_mul (by norm_num),
      natDegree_mul (pow_ne_zero _ hu) ht',natDegree_pow] at he'
    omega

theorem constant_constraint (hu : U ≠ 0) (hud : X*derivative U = 10*U)
    (ht : t.natDegree = 0) (hw : 2*W = U*(A-t^2)) (hf : eulerOp 28 1 (U^3-3*R) = 0)
    (he : C J*X^30 = -3*(U^3*t))
    (hc : -(C J*X^30)*G =
      3*(dRow 14 W*U^2-U*t*dRow 21 (2*U*(U*t))+A*dRow 28 R)) :
    eulerOp 8 3 A = 6*t*G+24*t^2 := by
  have ht' := derivative_eq_zero.mpr ht
  have hw' : 2*dRow 14 W = U*(4*(A-t^2)-X*derivative A) := by
    have hh := congrArg derivative hw
    norm_num [derivative_mul,derivative_pow,ht',map_ofNat] at hh
    unfold dRow
    push_cast
    linear_combination 14*hw - X*hh - (A-t^2)*hud
  have hl : dRow 21 (2*U*(U*t)) = 2*U^2*t := by
    unfold dRow
    norm_num [derivative_mul,ht']
    linear_combination -4*U*t*hud
  have hr : 3*dRow 28 R = -2*U^3 := by
    unfold dRow
    unfold eulerOp at hf
    norm_num [derivative_mul,derivative_pow,map_ofNat] at hf ⊢
    linear_combination -hf - 3*U^2*hud
  apply mul_left_cancel₀ (pow_ne_zero 3 hu)
  rw [he,hl] at hc
  unfold eulerOp
  push_cast
  linear_combination -2*hc - 3*U^2*hw' - 2*A*hr

theorem degree_clash (hd : U.natDegree = 10) (ht : t.natDegree = 0)
    (he : eulerOp 8 3 A = 6*t*G+24*t^2) (hg : G.natDegree ≤ 4)
    (hr : 4*R = (U*(A+3*t^2))^2) (hf : eulerOp 28 1 (U^3-3*R) = 0) : False := by
  have ha : A.natDegree ≤ 4 := by
    apply euler_degree he _ (by intro i hi; omega)
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      have hh := natDegree_mul_le (p := (6:Polynomial K)) (q := t)
      rw [natDegree_ofNat] at hh
      omega
    · apply natDegree_mul_le.trans
      rw [natDegree_ofNat,natDegree_pow]; omega
  have hs : (A+3*t^2).natDegree ≤ 4 := by
    apply (natDegree_add_le _ _).trans
    exact max_le ha (natDegree_mul_le.trans (by rw [natDegree_ofNat,natDegree_pow]; omega))
  have hh : R.natDegree ≤ 28 := by
    have hk := congrArg natDegree hr
    rw [← map_ofNat (C : K →+* Polynomial K),natDegree_C_mul (by norm_num),natDegree_pow] at hk
    have hle := natDegree_mul_le (p := U) (q := A+3*t^2)
    omega
  have hl : (3*R).natDegree < (U^3).natDegree := by
    rw [← map_ofNat (C : K →+* Polynomial K),natDegree_C_mul (by norm_num),natDegree_pow]
    omega
  have hk := natDegree_sub_eq_left_of_natDegree_lt hl
  rw [natDegree_pow] at hk
  have hn : U^3-3*R ≠ 0 := fun hz => by rw [hz,natDegree_zero] at hk; omega
  have := euler_kernel hf hn
  omega

theorem no84 {S T L : Plane K} (h : Small 7 3 4 30 1 2 S T L G J) : False := by
  obtain ⟨hr,hs,hf,he,hc⟩ := compare84 h
  have hn := mul_ne_zero (C_ne_zero.mpr h.jn) (pow_ne_zero 30 (X_ne_zero (R := K)))
  rw [he] at hn
  have hu : slice T 2 ≠ 0 := fun hz => hn (by rw [hz]; simp)
  obtain ⟨t,ht,he',hw,hR⟩ := factor hu hr hs
  rw [show (slice T 2)^2*slice T 1 = (slice T 2)^3*t by rw [ht]; ring] at he
  by_cases hz : t.eval 0 = 0
  · obtain ⟨_,_,hd,_⟩ := product30 h.jn he
    obtain ⟨ha,hb⟩ := degenerate84 hu hd (h.t_zero _) hf hz he' hR
    apply h.split (by decide) (by decide)
    rw [border_form h,ha,hb]; simp
  · obtain ⟨hd,hud,htd⟩ := forced10 h.jn he hz
    apply degree_clash hd htd _ h.gp hR hf
    apply constant_constraint hu hud htd hw hf he
    rw [ht] at hc ⊢
    exact hc

end J2.Double.Cubic
