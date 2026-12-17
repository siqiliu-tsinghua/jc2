module

public import J2.TwinTwelve.Return
public import J2.Coefficients.Translation
public import J2.Univariate.Reverse

/-! # The support and leading polynomial of the reciprocal table -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open MvPolynomial Residue Cover OneForty TwoRoots Sixfold Sixfold.Last

variable {K : Type*} [Field K] {P Q H F G S U V L : Plane K} {a b c d u t r z J : K}
    {f : Polynomial K} {m n e k i j R : ℕ}

theorem reverse_entry (hp : Bound (axis 0) P m) (hi : i+3*k = 3*m+j) :
    entry (reverse₃ m P) i k = entry P k j := by
  rw [entry,entry,reverse₃]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hh := high₃ hp v hv
  rw [rw₃,wt_mixed] at hh
  rw [reindex_monomial,coeff_monomial,coeff_monomial,rw₃,wt_mixed]
  split <;> split <;> try rfl
  · rename_i he hn
    rw [idx_eq_iff] at he
    exact (hn (exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega))).elim
  rename_i hn he
  subst v
  rw [idx_eq_iff,idx_left,idx_right] at hn
  omega

theorem adjust_bound {p q : ℤ} (hp : p ≤ 0) (hq : p ≤ q) :
    Bound (dir p q) (adjust₃ t c d) q :=
  ((((bound_y K _).sub ((((bound_x K _).pow 3).C_mul _).mono
    (by rw [dir_zero,dir_one]; omega))).add
    ((((bound_x K _).pow 2).C_mul _).mono (by rw [dir_zero,dir_one]; omega))).add
    (((bound_x K _).C_mul _).mono (by rw [dir_zero,dir_one]; omega)))

structure Regular (m : ℕ) (t c d : K) (P : Plane K) : Prop where
  cap : Bound (axis 0) P m
  bound : Bound (dir 1 0) (bend t c d m P) (↑(3*m:ℕ))

theorem reg (h : TwentyEightEnd.Side 7 2 e b P)
    (hp : Bound (axis 0) (sectionAt a t u e P) m) :
    Regular m t (-b) (tail a t u (-b) 0) (sectionAt a t u e P) :=
  ⟨hp,regular_bound h hp⟩

namespace Regular
variable (h : Regular m t c d P)
include h

theorem rev : Bound (axis 1) (reverse₃ m P) m := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := reindex_hit hv
  rw [wt_axis,idx_right]
  have := h.cap w hw
  rwa [wt_axis] at this

theorem degree : Bound (axis 1) (readBack t c d m P) m := by
  have hu : Bound (axis 1) (adjust₃ t c d) (axis 1 1) := by
    have he : axis 1 = dir 0 1 := by funext j; fin_cases j <;> rfl
    rw [he,dir_one]
    exact adjust_bound le_rfl (by decide)
  intro v hv
  obtain ⟨w,hw,rfl⟩ := reindex_hit hv
  rw [wt_axis,idx_right]
  have := h.rev.subst (bound_x _ _) hu w hw
  rwa [wt_axis] at this

omit h in
theorem reverse_side {A p M : ℤ} (hp : Bound (axis 0) P m)
    (hr : Bound (dir A (-p)) P M) :
    Bound (dir (-p) (A-3*p)) (reverse₃ m P) (M-3*m*p) := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := reindex_hit hv
  have := hr w hw
  rw [wt_dir] at this
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (high₃ hp _ hw)),
    rw₃,wt_mixed]
  push_cast
  linear_combination this

theorem side {A p M : ℤ} (hr : Bound (dir A (-p)) P M) (hp : 0 ≤ p) (ha : 2*p ≤ A) :
    Bound (dir p (A-3*p)) (readBack t c d m P) M := by
  have hb : Bound (dir (-p) (A-3*p)) (bend t c d m P) (M-3*m*p) :=
    (reverse_side h.cap hr).subst (bound_x _ _) (adjust_bound (by omega) (by omega))
  intro v hv
  obtain ⟨w,hw,rfl⟩ := reindex_hit hv
  have := hb w hw
  rw [wt_dir] at this
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h.bound _ hw)),wt_dir]
  push_cast
  linear_combination this

theorem top : slice (bend t c d m P) m = coeffX P m := by
  let p := -Polynomial.C t*Polynomial.X^3+Polynomial.C c*Polynomial.X^2+
    Polynomial.C d*Polynomial.X
  have he : subst (x K) (adjust₃ t c d) = translateY p := by
    rw [translateY]
    simp only [p,adjust₃,map_add,map_mul,map_pow,map_neg,along_X,along_C]
    congr 1
    ring
  rw [bend,he,h.rev.translateY_top]
  ext j
  rw [slice_coeff,coeffX_coeff,reverse_entry h.cap (by omega : j+3*m = 3*m+j)]

theorem lead (hd : (coeffX P m).natDegree = 3*m) :
    slice (readBack t c d m P) m = (coeffX P m).reverse := by
  ext i
  rw [slice_coeff,Polynomial.coeff_reverse,hd]
  by_cases hi : i ≤ 3*m
  · rw [Polynomial.revAt_le hi,← h.top,slice_coeff,readBack]
    exact h.bound.reindex_entry (by omega)
  have hl : 3*m < i := by omega
  rw [Polynomial.revAt_eq_self_of_lt hl,
    Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hl)]
  by_contra hn
  obtain ⟨v,hv,he⟩ := reindex_hit (mem_support_iff.mpr hn)
  have ht := congrArg (fun w : Exponent => w 0) he
  simp only [idx_left,wt_dir] at ht
  omega

end Regular

end J2.TwinTwelve
