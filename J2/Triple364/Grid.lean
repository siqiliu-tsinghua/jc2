module

public import J2.Triple364.Model
public import J2.Local.Change

/-! # Angular rows of the quintic and septic -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open MvPolynomial Residue IntegralAxis TwoRoots
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}

/-- Send the physical variables to T/w⁵ and w and clear w²ᵉ. -/
def lift5 (e : ℕ) := reindex (K := K) (dir 5 (-1)) (↑(2*e:ℕ)) 0

theorem lift5_entry (hp : Bound (dir 5 (-1)) P ↑(2*e:ℕ)) (he : 2*e + j = m + 5*i) :
    entry (lift5 e P) m i = entry P i j := by
  rw [lift5,entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := hp d hd
  rw [wt_dir] at hh
  rw [reindex_monomial,coeff_monomial,coeff_monomial,wt_dir]
  have h' : idx ((↑(2*e:ℕ):ℤ)-((d 0:ℤ)*5+d 1*(-1))).toNat (d 0) = idx m i ↔ d = idx i j := by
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
  low : ∀ i j, i+5*j < 2*e → entry P i j = 0
  high : Bound (dir 1 5) P (5*(e:ℤ))

theorem Folded.grid (h : Folded P e) :
    ∃ d : K, d ≠ 0 ∧ Table (C d*lift5 e P) e := by
  have hs (n : Exponent) (hn : n ∈ (lift5 e P).support) :
      2*e ≤ n 0+5*n 1 ∧ n 0+5*n 1 ≤ 5*e := by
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
    · rw [hi,lift5_entry h.tilt (j := e*3) (by omega)]
      simpa using inv_mul_cancel₀ hu
    have he : entry (lift5 e P) i e = 0 := by
      by_contra hz
      have := hs _ (mem_support_iff.mpr hz)
      simp only [idx_left,idx_right] at this
      omega
    simp [he,hi]
  · intro i j hl
    rw [entry_scale]
    suffices entry (lift5 e P) i j = 0 by simp [this]
    by_contra hn
    have := hs _ (mem_support_iff.mpr hn)
    simp only [idx_left,idx_right] at this
    omega
  apply Bound.C_mul
  intro n hn
  have := hs n hn
  rw [wt_dir]
  omega

theorem lift5_term (a : K) (i j : ℕ) (E : ℤ) :
    reindex (dir 5 (-1)) E 0 (C a * (x K^i*y K^j)) =
      C a*(x K^(E-((i:ℤ)*5+j*(-1))).toNat*y K^i) := by
  have he := monomial_pair (idx i j) a
  rw [idx_left,idx_right] at he
  rw [← he,reindex_term,wt_dir,idx_left,idx_right]

theorem lift5_jac {a b c d v r : K} (hp : Folded P 5) (hq : Folded Q 7)
    (hj : jac P Q = C a*x K^4+C b*x K^2+C c*x K+C d+C v*y K) :
    localJac 10 14 (C u*lift5 5 P) (C r*lift5 7 Q) =
      C (u*r*a)*y K^4+C (u*r*b)*(x K^10*y K^2)+C (u*r*c)*(x K^15*y K)+
      C (u*r*d)*x K^20+C (u*r*v)*x K^21 := by
  have hw : dir 5 (-1) = mixed (-1) (-5) := by funext i; fin_cases i <;> rfl
  have h₁ := hp.tilt
  have h₂ := hq.tilt
  rw [hw] at h₁ h₂
  have he := reindex_mixed h₁ h₂
  rw [← hw,hj] at he
  have ht : (-(↑(-1:ℤ):Plane K))*y K*(C a*x K^4+C b*x K^2+C c*x K+C d+C v*y K) =
      C a*(x K^4*y K^1)+C b*(x K^2*y K^1)+C c*(x K^1*y K^1)+
      C d*(x K^0*y K^1)+C v*(x K^0*y K^2) := by
    push_cast; ring
  rw [ht,map_add,map_add,map_add,map_add,lift5_term,lift5_term,lift5_term,lift5_term,
    lift5_term] at he
  norm_num at he
  change localJac 10 14 (lift5 5 P) (lift5 7 Q) =
    C a*y K^4+C b*(x K^10*y K^2)+C c*(x K^15*y K)+C d*x K^20+C v*x K^21 at he
  have hs : localJac 10 14 (C u*lift5 5 P) (C r*lift5 7 Q) =
      C u*C r*localJac 10 14 (lift5 5 P) (lift5 7 Q) := by
    simp only [localJac,radial,Derivation.leibniz,pderiv_C,smul_eq_mul]
    ring
  rw [hs,he]
  simp only [map_mul]
  ring

end J2.Triple364
