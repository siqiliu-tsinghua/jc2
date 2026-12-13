module

public import J2.Residue.Directional

/-! # Division along a weighted support edge -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {m : ℕ} {a b A B : ℤ}

theorem MonicY.divide_dir (h : MonicY P m) (hm : 0 < m)
    (hp : Bound (dir a b) P (m*b)) (hq : Bound (dir a b) Q B)
    (ht : Bound (axis 1) Q A) :
    ∃ L R : Plane K, Q = P*L+R ∧ Low R m ∧
      Bound (dir a b) L (B-m*b) ∧ Bound (dir a b) R B := by
  induction hn : A.toNat using Nat.strong_induction_on generalizing A Q with
  | h n ih =>
    by_cases hle : (m:ℤ) ≤ A
    · let W := along (slice Q A.toNat)*y K^(A-m).toNat
      have hw : Bound (dir a b) W (B-m*b) := by
        intro d hd
        have hd' := mem_support_iff.mp hd
        rw [← idx_eta d] at hd'
        change entry W (d 0) (d 1) ≠ 0 at hd'
        rw [← slice_coeff,show W = _ from rfl,slice_along_term] at hd'
        split at hd' <;> rename_i he
        · rw [slice_coeff] at hd'
          have hh := hq _ (mem_support_iff.mpr hd')
          rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (by omega : 0 ≤ A)] at hh
          rw [wt_dir,← he,Int.toNat_of_nonneg (by omega : 0 ≤ A-m),sub_mul]
          omega
        · exact (hd' (Polynomial.coeff_zero _)).elim
      have ht' := hq.sub ((hp.mul hw).mono (by omega : (m:ℤ)*b+(B-m*b) ≤ B))
      obtain ⟨L,R,he,hr,hl,hw'⟩ := ih _ (by omega : (A-1).toNat < n) ht'
        (h.cancel ht hle) rfl
      exact ⟨W+L,R,by rw [mul_add,add_assoc,← he]; ring,hr,hw.add hl,hw'⟩
    · exact ⟨0,Q,by simp,ht.mono (by omega),bound_zero _ _,hq⟩

theorem Bound.dir_invert (hp : Bound (dir a b) P A) (ha : 0 < a) :
    Bound (dir 1 b) (reindex (dir a b) A 1 P) A := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  rw [wt_dir,idx_left,idx_right,mul_one,Int.toNat_of_nonneg (sub_nonneg.mpr (hp _ hv)),wt_dir]
  have := mul_nonneg (Int.natCast_nonneg (v 0)) ha.le
  omega

theorem MonicY.dir_invert (h : MonicY P m) (hp : Bound (dir a b) P (m*b)) (ha : 0 < a) :
    MonicY (reindex (dir a b) (m*b) 1 P) m := by
  refine ⟨reindex_y _ h.bound,?_⟩
  have he := hp.dir_entry ha.ne' (show (↑(0:ℕ):ℤ)*a+↑(0:ℕ)+m*b = m*b by simp)
  rw [← slice_coeff P,h.top,Polynomial.coeff_one_zero] at he
  unfold entry at he
  rw [(hp.dir_invert ha).slice_corner,border_coeff,he,map_one]

end J2
