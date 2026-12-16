module

public import J2.SevenEight.Model
public import J2.Local.Change

/-! # The triangular table and bracket at the cubic corner -/

@[expose] public section
noncomputable section
namespace J2.SevenEight
open MvPolynomial Residue IntegralAxis TwoRoots

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}

/-- Send the physical variables to T/w⁴ and w and clear wᵉ. -/
def lift4 (e : ℕ) := reindex (K := K) (dir 4 (-1)) e 0

theorem lift4_entry (hp : Bound (dir 4 (-1)) P e) (he : e + j = m + 4*i) :
    entry (lift4 e P) m i = entry P i j := by
  rw [lift4,entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := hp d hd
  rw [wt_dir] at hh
  rw [reindex_monomial,coeff_monomial,coeff_monomial,wt_dir]
  have h' : idx ((e:ℤ)-((d 0:ℤ)*4+d 1*(-1))).toNat (d 0) = idx m i ↔ d = idx i j := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨h₁,rfl⟩
      exact exp_ext (by simp) (by rw [idx_right]; omega)
    · rintro rfl
      simp only [idx_left,idx_right,and_true]
      omega
  simp only [h']

structure Table (P : Plane K) (e : ℕ) : Prop where
  monic : MonicY P e
  low : ∀ i j, i+4*j < e → entry P i j = 0
  high : Bound (dir 1 4) P (4*(e:ℤ))

theorem Folded.grid (h : Folded P e) :
    ∃ d : K, d ≠ 0 ∧ Table (C d*lift4 e P) e := by
  have hs (n : Exponent) (hn : n ∈ (lift4 e P).support) :
      e ≤ n 0+4*n 1 ∧ n 0+4*n 1 ≤ 4*e := by
    obtain ⟨v,hv,rfl⟩ := reindex_hit hn
    have hx := h.tilt v hv
    have hy := h.high v hv
    rw [wt_dir] at hx ⊢
    rw [wt_axis] at hy
    simp only [idx_left,idx_right]
    omega
  let u := entry P e (e*3)
  have hu : u ≠ 0 := h.lead
  refine ⟨u⁻¹,inv_ne_zero hu,⟨?_,?_⟩,?_,?_⟩
  · apply Bound.C_mul
    intro n hn
    have := hs n hn
    rw [wt_axis]
    omega
  · ext i
    rw [slice_coeff,entry_scale,Polynomial.coeff_one]
    by_cases hi : i = 0
    · rw [hi,lift4_entry h.tilt (j := e*3) (by omega)]
      simpa using inv_mul_cancel₀ hu
    have he : entry (lift4 e P) i e = 0 := by
      by_contra hz
      have := hs _ (mem_support_iff.mpr hz)
      simp only [idx_left,idx_right] at this
      omega
    simp [he,hi]
  · intro i j hl
    rw [entry_scale]
    suffices entry (lift4 e P) i j = 0 by simp [this]
    by_contra hn
    have := hs _ (mem_support_iff.mpr hn)
    simp only [idx_left,idx_right] at this
    omega
  apply Bound.C_mul
  intro n hn
  have := hs n hn
  rw [wt_dir]
  omega

theorem lift4_term (a : K) (i j : ℕ) (E : ℤ) :
    reindex (dir 4 (-1)) E 0 (C a * (x K^i*y K^j)) =
      C a*(x K^(E-((i:ℤ)*4+j*(-1))).toNat*y K^i) := by
  have he := monomial_pair (idx i j) a
  rw [idx_left,idx_right] at he
  rw [← he,reindex_term,wt_dir,idx_left,idx_right]

theorem lift4_jac {u v : K} (hp : Folded P 7) (hq : Folded Q 8)
    (hj : jac P Q = C a*x K^3+C b*x K+C c+C t*y K) :
    localJac 7 8 (C u*lift4 7 P) (C v*lift4 8 Q) =
      C (u*v*a)*y K^3+C (u*v*b)*(x K^8*y K)+C (u*v*c)*x K^12+C (u*v*t)*x K^13 := by
  have hw : dir 4 (-1) = mixed (-1) (-4) := by funext i; fin_cases i <;> rfl
  have h₁ := hp.tilt
  have h₂ := hq.tilt
  rw [hw] at h₁ h₂
  have he := reindex_mixed h₁ h₂
  rw [← hw,hj] at he
  have ht : (-(↑(-1:ℤ):Plane K))*y K*(C a*x K^3+C b*x K+C c+C t*y K) =
      C a*(x K^3*y K^1)+C b*(x K^1*y K^1)+C c*(x K^0*y K^1)+C t*(x K^0*y K^2) := by
    push_cast; ring
  rw [ht,map_add,map_add,map_add,lift4_term,lift4_term,lift4_term,lift4_term] at he
  norm_num at he
  change localJac 7 8 (lift4 7 P) (lift4 8 Q) =
    C a*y K^3+C b*(x K^8*y K)+C c*x K^12+C t*x K^13 at he
  have hs : localJac 7 8 (C u*lift4 7 P) (C v*lift4 8 Q) =
      C u*C v*localJac 7 8 (lift4 7 P) (lift4 8 Q) := by
    simp only [localJac,radial,Derivation.leibniz,pderiv_C,smul_eq_mul]
    ring
  rw [hs,he]
  simp only [map_mul]
  ring

end J2.SevenEight
