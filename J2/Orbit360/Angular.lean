module

public import J2.Orbit360.Octic
public import J2.Transfer.Arc

/-! # A retained horizontal index at an inward face -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Residue

variable {K : Type*} [Field K] {P Q R B V H Z T U : Plane K}
    {a b m n i j k l t r N M : ℕ} {c v : K} {w : Weight} {e : ℤ}

def ang (a b n : ℕ) (P : Plane K) : Plane K := reindex (inward a b) (-(n:ℤ)) 0 P

theorem ang_read (h : Bound (inward a b) P (-(n:ℤ))) (ha : 0 < a)
    (he : n+t = b*i+a*j) : entry (ang a b n P) t i = entry P i j := by
  rw [ang,entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,MvPolynomial.coeff_sum]
  conv_rhs => rw [P.as_sum,MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hh := h d hd
  rw [wt_inward,neg_le_neg_iff,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add] at hh
  rw [reindex_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial,wt_inward,← Nat.cast_mul,
    ← Nat.cast_mul,← Nat.cast_add]
  have h' : idx (-↑n+↑(b*d 0+a*d 1:ℕ):ℤ).toNat (d 0) = idx t i ↔ d = idx i j := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨h₁,rfl⟩
      exact exp_ext (by simp) (by simp only [idx_right]; exact Nat.eq_of_mul_eq_mul_left ha (by omega))
    · rintro rfl
      simp only [idx_left,idx_right,and_true]
      omega
  simp only [sub_neg_eq_add,h']

theorem ang_hit (h : Bound (inward a b) P (-(n:ℤ)))
    (he : entry (ang a b n P) t i ≠ 0) : ∃ j, n+t = b*i+a*j := by
  obtain ⟨d,hd,hd'⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr
    (show (reindex (inward a b) (-(n:ℤ)) 0 P).coeff (idx t i) ≠ 0 from he))
  have hh := h d hd
  obtain ⟨rfl,rfl⟩ := idx_eq_iff.mp hd'
  rw [wt_inward,neg_le_neg_iff,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add] at hh
  exact ⟨d 1,by rw [wt_inward,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add]; omega⟩

theorem ang_mul (hp : Bound (inward a b) P (-(m:ℤ)))
    (hq : Bound (inward a b) Q (-(n:ℤ))) :
    ang a b (m+n) (P*Q) = ang a b m P * ang a b n Q := by
  rw [ang,Nat.cast_add,neg_add,hp.reindex_mul hq]; rfl

theorem ang_unpad (h : Bound (inward a b) P (-(n:ℤ))) :
    ang a b 0 P = x K^n * ang a b n P := by
  rw [ang,Nat.cast_zero,neg_zero,h.reindex_raise (by omega : -(n:ℤ) ≤ 0),
    zero_sub,neg_neg,Int.toNat_natCast]
  rfl

theorem ang_zero (a b : ℕ) (P Q : Plane K) :
    ang a b 0 (P*Q) = ang a b 0 P * ang a b 0 Q :=
  ang_mul (m := 0) (n := 0) (by simpa using nonpos P a b) (by simpa using nonpos Q a b)

theorem ang_basic (a b i j : ℕ) (c : K) :
    ang a b 0 (MvPolynomial.C c * (x K^i*y K^j)) =
      MvPolynomial.C c * (x K^(b*i+a*j)*y K^i) := by
  have hh := monomial_pair (idx i j) c
  rw [idx_left,idx_right] at hh
  rw [ang,← hh,reindex_term,wt_inward,idx_left,idx_right,Nat.cast_zero,neg_zero,
    zero_sub,neg_neg,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]

theorem ang_axis (a b i : ℕ) :
    ang a b 0 (x K^i) = x K^(b*i)*y K^i := by simpa using ang_basic a b i 0 (1 : K)

theorem ang_y (a b m : ℕ) : ang a b (a*m) (y K^m) = 1 := by
  have hh := reindex_term (inward a b) (-(↑(a*m:ℕ):ℤ)) 0 (idx 0 m) (1:K)
  simpa [ang,monomial_pair,wt_inward] using hh

theorem ang_nonpos (a b : ℕ) (P : Plane K) : Bound (dir (-1) b) (ang a b 0 P) 0 := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  rw [wt_dir,idx_left,idx_right,Nat.cast_zero,neg_zero,wt_inward,zero_sub,neg_neg,
    Int.toNat_of_nonneg (by positivity),mul_comm (↑(v 0):ℤ) (↑b)]
  have := mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg (v 1))
  omega

theorem ang_low (hp : Bound (inward a b) P (-(n:ℤ))) (h : Low P m) (hm : 0 < m) :
    Bound (dir 1 (-↑b)) (ang a b n P) (↑(a*(m-1):ℕ)-n) := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  rw [wt_dir,idx_left,idx_right,mul_one,Int.toNat_of_nonneg (sub_nonneg.mpr (hp _ hv)),
    wt_inward,mul_neg,mul_comm (↑(v 0):ℤ) (↑b)]
  have hh := h v hv
  rw [wt_axis] at hh
  have hh' := Nat.mul_le_mul_left a (show v 1 ≤ m-1 by omega)
  rw [← Nat.cast_mul]
  omega

end J2.Orbit360
