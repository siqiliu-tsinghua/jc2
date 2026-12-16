module

public import J2.FoldPlane.Shift

/-! # Degree bounds for the common square root and the folded coefficients -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}
variable {H : Polynomial K} {A B D E M N : Plane K}
variable {T Z : Plane K} {c t u v : K}

def Width (P : Plane K) (n : ℕ) := ∀ k m, n < k → tab P k m = 0

theorem width_iff : Width P n ↔ Bound (axis 1) P n := by
  constructor
  · intro h d hd
    rw [wt_axis]
    by_contra! hn
    have he := h _ (d 0) (by exact_mod_cast hn : n < d 1)
    unfold tab entry at he
    rw [show idx (d 0) (d 1) = d from exp_ext (by simp) (by simp)] at he
    exact mem_support_iff.mp hd he
  intro h k m hk
  by_contra hn
  have he := h _ (mem_support_iff.mpr hn)
  rw [wt_axis,idx_right] at he
  omega

theorem row_width (h : ∀ k, n < k → tab P k i = 0) :
    (coeffX P i).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeffX_coeff]; exact h _ hk

theorem Width.row (h : Width P n) (i : ℕ) : (coeffX P i).natDegree ≤ n :=
  row_width fun k hk => h k i hk

theorem Width.of_row (h : ∀ i, (coeffX P i).natDegree ≤ n) : Width P n := by
  intro k m hk
  rw [tab,← coeffX_coeff]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((h _).trans_lt hk)

theorem Width.drop (h : Width (x K^n*P) r) : Width P r := by
  apply Width.of_row
  intro i
  rw [← coeffX_pad P n i]
  exact h.row _

theorem diag_width (K : Type*) [Field K] (n : ℕ) :
    Bound (axis 1) (diag K n) n := by
  exact ((((bound_x K (axis 1)).pow n).mul ((bound_y K _).pow n))).mono (by simp [axis])

open Polynomial in
theorem cancel_degree (h : H.natDegree = r) (hh : H ≠ 0) {f : Polynomial K}
    (he : (H*f).natDegree ≤ r+s) : f.natDegree ≤ s := by
  by_cases hf : f = 0
  · simp [hf]
  rw [natDegree_mul hh hf,h] at he
  omega

variable [CharZero K]

open Polynomial in
theorem square_width (h : Agree 3 P (A^2)) (ht : Bound (axis 0) A 2)
    (ha : (border A).natDegree = 3)
    (hp : ∀ i, i < 3 → (coeffX P i).natDegree ≤ 6) : Width A 3 := by
  have hh : border A ≠ 0 := ne_zero_of_natDegree_gt (show 0 < (border A).natDegree by omega)
  have h₁ : (coeffX A 1).natDegree ≤ 3 := by
    have he := coeffX_eq h (by decide : 1 < 3)
    rw [sq,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_one,
      Nat.sub_zero,Nat.sub_self,coeffX_zero] at he
    have hw : coeffX P 1 = 2*(border A*coeffX A 1) := by linear_combination he
    have hd := hp 1 (by decide)
    rw [hw,← map_ofNat (Polynomial.C : K →+* K[X]) 2,natDegree_C_mul (by norm_num)] at hd
    exact cancel_degree ha hh (s := 3) (by simpa using hd)
  apply Width.of_row
  intro i
  by_cases hi : i ≤ 2
  · interval_cases i
    · simpa using ha.le
    · exact h₁
    have he := coeffX_eq h (by decide : 2 < 3)
    norm_num [sq,coeffX_mul,Finset.sum_range_succ] at he
    have hw : coeffX P 2-coeffX A 1^2 = 2*(border A*coeffX A 2) := by
      linear_combination he
    have hd := (natDegree_sub_le (coeffX P 2) (coeffX A 1^2)).trans
      (max_le (hp 2 (by decide)) (by rw [natDegree_pow]; omega))
    rw [hw,← map_ofNat (Polynomial.C : K →+* K[X]) 2,natDegree_C_mul (by norm_num)] at hd
    exact cancel_degree ha hh (s := 3) (by simpa using hd)
  rw [ht.coeffX_zero (by omega),natDegree_zero]; decide

open Polynomial in
omit [CharZero K] in
theorem quotient_width (h : Agree n W (A*M)) (hw : ∀ i, i < n → (coeffX W i).natDegree ≤ r+s)
    (ha : Width A r) (hd : (border A).natDegree = r) (hn : border A ≠ 0) :
    ∀ i, i < n → (coeffX M i).natDegree ≤ s := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have he := coeffX_eq h hi
    rw [coeffX_mul,Finset.sum_range_succ',coeffX_zero,Nat.sub_zero] at he
    apply cancel_degree hd hn
    rw [eq_sub_iff_add_eq'.mpr he.symm]
    refine (natDegree_sub_le _ _).trans (max_le (hw _ hi) ?_)
    apply natDegree_sum_le_of_forall_le
    intro k hk
    rw [Finset.mem_range] at hk
    exact natDegree_mul_le.trans (Nat.add_le_add (ha.row _) (ih _ (by omega) (by omega)))

theorem double_width : Width (2*P) n ↔ Width P n := by
  have he : (2:Plane K) = C 2 := by rw [map_ofNat]
  simp only [Width,he,tab,entry_scale,mul_eq_zero,show (2:K) ≠ 0 by norm_num,false_or]

namespace Width

omit [CharZero K] in
theorem number (h : Width P n) (m : ℕ) : Width ((m:Plane K)*P) n := by
  rw [← map_natCast (C : K →+* Plane K)]
  exact width_iff.mpr ((width_iff.mp h).C_mul _)

omit [CharZero K] in
theorem mul (h : Width P n) (g : Width Q m) : Width (P*Q) (n+m) :=
  width_iff.mpr (((width_iff.mp h).mul (width_iff.mp g)).mono (by simp))

omit [CharZero K] in
theorem pow (h : Width P n) (m : ℕ) : Width (P^m) (m*n) :=
  width_iff.mpr (((width_iff.mp h).pow m).mono (by simp))

omit [CharZero K] in
theorem mono (h : Width P n) (he : n ≤ m) : Width P m :=
  fun k i hk => h k i (by omega)

omit [CharZero K] in
theorem add (h : Width P n) (g : Width Q n) : Width (P+Q) n :=
  width_iff.mpr ((width_iff.mp h).add (width_iff.mp g))

omit [CharZero K] in
theorem sub (h : Width P n) (g : Width Q n) : Width (P-Q) n :=
  width_iff.mpr ((width_iff.mp h).sub (width_iff.mp g))

end Width

theorem Shift.width (h : Shift P Q W A M (x K^6*N) U V E z J)
    (hl : Expansion P Q W A B N J) (ha : Width A 3) (hp : Width P 8) (hq : Width Q 12) :
    Width U 8 ∧ Width V 12 := by
  have hs : Width (step z) 4 := width_iff.mpr ((diag_width K 4).C_mul z)
  have hb : Width (x K^3*B) 8 := by
    rw [eq_sub_iff_add_eq'.mpr hl.first.symm]
    exact hp.sub ((ha.pow 2).mono (by decide))
  have hu : Width U 8 := by
    intro k i hk
    rcases lt_or_ge i 7 with hi|hi
    · rw [tab,h.first_low.entry_eq hi]
      exact (hp.add ((hs.mul (ha.number 2)).mono (by decide))) k i hk
    rw [tab,← coeffX_coeff,h.top.coeffX_zero (by omega),Polynomial.coeff_zero]
  have hn : Width (x K^6*N) 12 := by
    rw [eq_sub_iff_add_eq'.mpr hl.second.symm,show 3*x K^3*A*B = 3*(A*(x K^3*B)) by ring]
    exact (hq.number 2).sub (((ha.pow 3).number 2).mono (by decide) |>.add
      (((ha.mul hb).number 3).mono (by decide)))
  refine ⟨hu,double_width.mp ?_⟩
  obtain ⟨u,he⟩ := h.higher
  rw [he,mul_assoc (3:Plane K)]
  have hr : Width (A+step z) 4 := (ha.mono (by decide)).add hs
  have hd := hu.sub (hr.pow 2)
  have hj : Width (C u*diag K 8) 8 := width_iff.mpr ((diag_width K 8).C_mul u)
  exact ((((hr.pow 3).number 2).add ((hr.mul hd).number 3)).add hn).add
    (((hj.mul ha).number 2).mono (by decide))

end J2.FoldPlane
