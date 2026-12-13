module

public import J2.Residue.Weight

/-! # Reversing the first variable with the vertical degree kept fixed -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q L R : Plane K} {m n i j u γ : ℕ} {A δ : ℤ}

theorem MonicY.divide_level (h : MonicY P m) (hm : 0 < m)
    (hp : Level (dir 1 γ) P m) (hq : Level (dir 1 γ) Q n) (ha : A ≤ n)
    (ht : Bound (axis 1) Q A) :
    ∃ L R : Plane K, Q = P*L+R ∧ Low R m ∧
      Bound (dir 1 γ) L ((n-(m:ℤ))*γ) ∧ Level (dir 1 γ) R n := by
  induction hn : A.toNat using Nat.strong_induction_on generalizing A Q with
  | h x ih =>
    by_cases hle : (m:ℤ) ≤ A
    · let W := along (slice Q A.toNat)*y K^(A-m).toNat
      have hd := hq.slice_degree (j := A.toNat) (n := ((n:ℤ)-A).toNat*γ) (by
        rw [dir_one,Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ (n:ℤ)-A),
          Int.toNat_of_nonneg (by omega : 0 ≤ A)]
        exact le_of_eq (by ring))
      have hw : Bound (dir 1 γ) W ((n-(m:ℤ))*γ) := by
        apply ((along_degree hd γ).mul ((bound_y _ _).pow _)).mono
        rw [dir_one,Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ (n:ℤ)-A),
          Int.toNat_of_nonneg (by omega : 0 ≤ A-m)]
        exact le_of_eq (by ring)
      have ht' : Level (dir 1 γ) (Q-P*W) n := hq.sub ((hp.mul hw).mono (by
        rw [dir_one]; exact le_of_eq (by ring)))
      obtain ⟨L,R,he,hr,hl,hw'⟩ := ih _ (by omega : (A-1).toNat < x) ht' (by omega)
        (h.cancel ht hle) rfl
      exact ⟨W+L,R,by rw [mul_add,add_assoc,← he]; ring,hr,hw.add hl,hw'⟩
    · exact ⟨0,Q,by simp,ht.mono (by omega),bound_zero _ _,hq⟩

theorem reindex_y {w : Weight} (R : ℤ) (h : Bound (axis 1) P A) :
    Bound (axis 1) (reindex w R 1 P) A := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  rw [wt_axis,idx_right,← wt_axis]
  exact h _ hv

theorem Bound.reindex_entry (hp : Bound (dir 1 δ) P A)
    (he : (i:ℤ)+u+j*δ = A) :
    entry (reindex (dir 1 δ) A 1 P) u j = entry P i j := by
  rw [entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := hp d hd
  rw [wt_dir,mul_one] at hh
  rw [reindex_monomial,coeff_monomial,coeff_monomial,wt_dir,mul_one]
  have h' : idx (A-((d 0:ℤ)+d 1*δ)).toNat (d 1) = idx u j ↔ d = idx i j := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨h₁,rfl⟩
      exact exp_ext (by rw [idx_left]; omega) (by simp)
    · rintro rfl
      simp only [idx_left,idx_right,and_true]
      omega
  simp only [h']

theorem Bound.invert_level (hp : Bound (dir 1 δ) P A) :
    Bound (dir 1 δ) (reindex (dir 1 δ) A 1 P) A := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  rw [wt_dir,idx_left,idx_right,mul_one,Int.toNat_of_nonneg (sub_nonneg.mpr (hp _ hv)),wt_dir,
    mul_one]
  omega

theorem MonicY.invert (h : MonicY P m) (hp : Bound (dir 1 δ) P (m*δ)) :
    MonicY (reindex (dir 1 δ) (m*δ) 1 P) m := by
  refine ⟨reindex_y _ h.bound,?_⟩
  have he := hp.reindex_entry (show (↑(0:ℕ):ℤ)+↑(0:ℕ)+m*δ = m*δ by simp)
  rw [← slice_coeff P,h.top,Polynomial.coeff_one_zero] at he
  unfold entry at he
  rw [hp.invert_level.slice_corner,border_coeff,he,map_one]

namespace Residue

structure Table (P Q R : Plane K) (m n γ : ℕ) : Prop where
  monic : MonicY P m
  first : Bound (dir 1 γ) P (m*↑γ)
  second : Bound (dir 1 γ) Q (n*↑γ)
  low : Low R m
  numerator : Bound (dir 1 γ) R (n*↑γ)
  div : ∃ L : Plane K, Bound (dir 1 γ) L ((n-(m:ℤ))*γ) ∧ Q = P*L+R

theorem table (h : MonicY P m) (hm : 0 < m) (hg : 0 < γ)
    (hp : Bound (dir 1 γ) P (m*↑γ)) (hq : Bound (dir 1 γ) Q (n*↑γ)) :
    ∃ R : Plane K, Table P Q R m n γ := by
  obtain ⟨L,R,he,hr,hl,hw⟩ := h.divide_level hm hp hq le_rfl (hq.axis_of_level (by omega))
  exact ⟨R,h,hp,hq,hr,hw,L,hl,he⟩

theorem Table.forward (h : Table P Q R m n γ) (N : ℕ) : Piece P Q P R m N := by
  obtain ⟨L,_,he⟩ := h.div
  exact whole h.monic h.low ⟨L,by rw [he,add_sub_cancel_right]⟩ N

def invert (γ m : ℕ) (P : Plane K) := reindex (dir 1 γ) (m*(γ:ℤ)) 1 P

theorem Table.reverse (h : Table P Q R m n γ) (N : ℕ) :
    Piece (invert γ m P) (invert γ n Q) (invert γ m P) (invert γ n R) m N := by
  obtain ⟨L,hl,he⟩ := h.div
  apply whole (h.monic.invert h.first) (reindex_y _ h.low)
  refine ⟨reindex (dir 1 γ) ((n-(m:ℤ))*γ) 1 L,?_⟩
  unfold invert
  rw [← map_sub,he,add_sub_cancel_right,← h.first.reindex_mul hl,
    show (m:ℤ)*γ+(n-(m:ℤ))*γ = n*(γ:ℤ) by ring]

theorem Table.reverse_entry (h : Table P Q R m n γ) (he : i+u+j*γ = n*γ) :
    entry (invert γ n R) u j = entry R i j :=
  h.numerator.reindex_entry (by exact_mod_cast he)

theorem Table.source {E F E' F' : ℕ} {c : ℤ} (h : Table P Q R m n γ)
    (hj : Source P Q E F c) (hc : c ≤ (E:ℤ)+F) (he : E+E' = m*γ) (hf : F+F' = n*γ) :
    Source (invert γ m P) (invert γ n Q) E' F' (γ-c) := by
  obtain ⟨J,hJ⟩ := hj
  have hw : dir 1 (γ:ℤ) = inward (-γ) (-1) := by funext i; simp [inward]
  have hp := h.first
  have hq := h.second
  rw [hw] at hp hq
  have ht := inward_source hp hq hJ
  have he' : (E:ℤ)+E' = m*(γ:ℤ) := by exact_mod_cast he
  have hf' : (F:ℤ)+F' = n*(γ:ℤ) := by exact_mod_cast hf
  rw [← hw,Int.toNat_of_nonneg (sub_nonneg.mpr hc),neg_one_mul,neg_one_mul,neg_one_mul,
    show -(E:ℤ)+m*γ = E' by omega,show -(F:ℤ)+n*γ = F' by omega,
    show (m:ℤ)*γ+n*γ+ -γ+ -((E:ℤ)+F-c) = E'+(F':ℤ)-(γ-c) by omega] at ht
  exact ⟨_,ht⟩

end Residue

end J2
