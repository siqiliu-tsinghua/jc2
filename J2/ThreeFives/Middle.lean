module

public import J2.ThreeFives.Old

/-! # Polynomiality and total degree after the two reverse centres -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open MvPolynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q T U V : Plane K} {E F e r s i j : ℕ} {z t L d J : K}

namespace Side
variable (h : Side P E L d)
include h

theorem middle_hit {m : Exponent} (hm : m ∈ (middle E P).support) :
    ∃ v ∈ P.support, (E:ℤ)-v 0+v 1 = 3*m 1 ∧ (m 0:ℤ) = E+m 1-(v 1:ℤ) := by
  obtain ⟨l,hl,rfl⟩ := reindex_hit hm
  obtain ⟨v,hv,he,hy⟩ := h.old_hit hl
  have hh := h.mixed_bound _ hl
  rw [wt_mixed] at hh
  rw [idx_left,idx_right,wt_mixed]
  exact ⟨v,hv,he,by omega⟩

theorem identity :
    y K^E*middle E P = subst (x K*y K) (y K) (axisForm E P) := by
  rw [middle,axisForm,(old E P).as_sum,map_sum,Finset.mul_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hh := h.mixed_bound _ hm
  rw [reindex_term,reindex_term,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,mul_pow]
  have he : E+m 0 = ((E:ℤ)-wt (mixed 1 1) m).toNat+m 1 := by
    rw [wt_mixed] at hh ⊢
    omega
  rw [mul_left_comm, mul_left_comm (y K^E),← pow_add,he,pow_add]
  ring

theorem lower : Bound (inward 1 1) (center d (middle E P)) (-↑E) := by
  by_cases hn : d = 0
  · have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
    rw [hn,hc,AlgHom.id_apply]
    intro m hm
    obtain ⟨v,hv,he,hy⟩ := h.middle_hit hm
    have hh := (h.other.resolve_right (fun k => k.1 hn)).2 _ hv
    rw [wt_dir] at hh
    rw [wt_inward]
    omega
  let Y := y K+C d
  have hy : Top (inward 1 1) Y 0 := by
    refine ⟨((bound_y K _).mono (by decide)).add (bound_C _ _),?_⟩
    rw [show Y = y K+C d from rfl,map_add,(bound_y K (inward 1 1)).face_zero (by decide),
      zero_add]
    exact (top_C _ hn).ne
  have hf := (h.axis_second hn).subst ((bound_x K (inward 1 1)).mul hy.bound) (bound_y K _)
  have he : Y^E*center d (middle E P) =
      subst (x K*Y) (y K) (center d (axisForm E P)) := by
    have hh := congrArg (center d) h.identity
    simpa only [center,Y,map_mul,map_pow,map_add,subst_subst,subst_x,subst_y,subst_C] using hh
  rw [← he] at hf
  by_cases hp : center d (middle E P) = 0
  · rw [hp]; exact bound_zero _ _
  obtain ⟨u,ht⟩ := top_exists (inward 1 1) hp
  have := ((hy.pow E).mul ht).le hf
  exact ht.bound.mono (by omega)

theorem degree : Bound ordinary (chart E d P) E := by
  have hh : Bound (dir 1 2) (middle E P) (2*E) := by
    intro m hm
    obtain ⟨v,hv,he,hy⟩ := h.middle_hit hm
    rw [wt_dir]
    omega
  have hb := hh.subst (bound_x _ _) ((bound_y _ _).add ((bound_C _ _).mono (by decide))) (V := y K+C d)
  intro m hm
  obtain ⟨v,hv,rfl⟩ := reindex_hit hm
  have ht := hb _ hv
  have hl := h.lower _ hv
  rw [wt_dir] at ht
  rw [wt_inward] at hl
  rw [wt_ordinary,degree_pair,idx_left,idx_right,wt_inward]
  omega

variable {M : Type*} [Field M]

omit h in
theorem mixed_one_at (ht : Bound (mixed 1 1) T E) (f : K →+* M) {a : M} (ha : a ≠ 0) (b : M) :
    atPair f a b (reindex (mixed 1 1) E 0 T) = a^E*atPair f (a*b) a⁻¹ T := by
  rw [T.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have he : a^((E:ℤ)-wt (mixed 1 1) m).toNat = a^E*(a^(m 0)*(a⁻¹)^(m 1)) := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (ht _ hm)),
      ← zpow_natCast _ E,← zpow_natCast _ (m 0),inv_pow,← zpow_natCast _ (m 1),
      ← zpow_neg,← zpow_add₀ ha,← zpow_add₀ ha]
    congr 1
    rw [wt_mixed]
    ring
  rw [reindex_term,monomial_pair,map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,
    map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,mul_pow,he]
  ring

theorem chart_at (f : K →+* M) {a : M} (ha : a ≠ 0) (b : M) :
    atPair f a b (chart E d P) = atPair f (a*(a*b+f d)) a⁻¹ (old E P) := by
  rw [chart,at_reindex h.lower f ha,inward_zero,inward_one,neg_neg,zpow_one,
    center,at_subst,at_x,map_add,at_y,at_C,middle,mixed_one_at h.mixed_bound f ha,
    zpow_neg,zpow_natCast,inv_mul_cancel_left₀ (pow_ne_zero _ ha)]

theorem axis_at (f : K →+* M) {a : M} (ha : a ≠ 0) (b : M) :
    atPair f a b (center (-L) (axisForm E P)) =
      a^E*atPair f a (a⁻¹*(b-f L)) (old E P) := by
  rw [center,at_subst,at_x,map_add,at_y,at_C,map_neg,axisForm,at_reindex h.mixed_bound f ha,
    mixed_zero,mixed_one,neg_neg,zpow_one,zpow_neg_one,zpow_natCast,sub_eq_add_neg]

theorem at_origin (f : K →+* M) {a b : M} (ha : a ≠ 0) (hb : a*b+f d ≠ 0) :
    atPair f (a*(a*b+f d)) (a*b+f d+f L) (center (-L) (axisForm E P)) =
      (a*(a*b+f d))^E*atPair f a b (chart E d P) := by
  rw [h.axis_at f (mul_ne_zero ha hb),h.chart_at f ha,add_sub_cancel_right,
    show (a*(a*b+f d))⁻¹*(a*b+f d) = a⁻¹ by field_simp]

end Side

end J2.ThreeFives
