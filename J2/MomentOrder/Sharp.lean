module

public import J2.MomentOrder.Infinity
public import J2.Poles.PrincipalBound

/-! # Root multiplicities when the first surviving moment is extremal -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q G R U V : Plane K} {W A : K[X]}
    {d i m E F c u : ℕ} {w : Weight}

theorem along_direction (A : K[X]) {a b : ℤ} (ha : 0 < a) :
    Bound (dir a b) (along A) (A.natDegree*a) := by
  intro t ht
  have h₁ := along_degree le_rfl 0 t ht
  have h₂ := along_bound A t ht
  rw [wt_axis] at h₂
  rw [wt_dir,mul_one,mul_zero,add_zero] at h₁
  rw [wt_dir,show t 1 = 0 by omega,Nat.cast_zero,zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_right h₁ ha.le

variable [CharZero K] [IsAlgClosed K]

/-- A weighted polynomial moment of degree at least F-E attains the
extremal order at a corner. Some root has multiplicity an integral
multiple of m/(d+1), before any coprimality test on its multiplicity. -/
theorem sharp (h : Poly P (y K^d*Q) m W) (hz : Below P Q m d) (hm : 0 < m)
    (ht : (slice P m).natDegree = E) (hj : Source P Q E F (↑c)) (hc : c ≤ E+F)
    (hi : W.coeff i ≠ 0) (hi' : F ≤ E+i) (hx : 0 < w 0) (hy : 0 < w 1)
    (hp : CornerBound w P E m) :
    ∃ (z : K) (k q : ℕ), 0 < k ∧ k ≤ m ∧
      (faceCol w (wt w (idx E m)) P).rootMultiplicity z = k ∧
      q ≤ d ∧ (d+1)*k = (q+1)*m := by
  have hn : W ≠ 0 := fun he => hi (by rw [he,coeff_zero])
  have hw : dir (w 0) (w 1) = w := by funext t; fin_cases t <;> rfl
  obtain ⟨A,R,hA,g,hR⟩ := h.data
  have h₀ : A ≠ 0 := fun he => hA (by rw [he,eval_zero])
  have h₁ : slice R (m-1) ≠ 0 := by rw [hR]; exact mul_ne_zero (mul_ne_zero h₀ h.nonzero) hn
  obtain ⟨z,k,q,hk,hkm,ho,hq,hh,he⟩ := signed_place g hz h.height hm hx.ne'
    (b := w 1) (r := wt w (idx E m)) (by rwa [hw]) (along_direction A hx)
    (j := E) (by rw [wt_idx]) (by rw [← ht,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h.nonzero)
    (i := (slice R (m-1)).natDegree) (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h₁)
    hj (by omega) (by rw [wt_idx]; nlinarith) (by
      rw [wt_idx]
      have := mul_nonneg (mul_nonneg hx.le (Int.natCast_nonneg c)) (Int.natCast_nonneg m)
      linear_combination this)
  rw [hw] at ho
  refine ⟨z,k,q,hk,hkm,ho,hq,le_antisymm hh ?_⟩
  rw [hR,natDegree_mul (mul_ne_zero h₀ h.nonzero) hn,natDegree_mul h₀ h.nonzero,ht,
    Nat.cast_add,Nat.cast_add,wt_idx] at he
  have hd := le_natDegree_of_ne_zero hi
  have hs := mul_nonneg (mul_nonneg hx.le (show 0 ≤ (E:ℤ)+W.natDegree-F by omega))
    (Int.natCast_nonneg k)
  zify
  apply le_of_mul_le_mul_right _ hy
  linear_combination he + hs

theorem pure (h : Poly P (y K^d*Q) m W) (hz : Below P Q m d) (hm : 0 < m)
    (ht : (slice P m).natDegree = E) (hj : Source P Q E F (↑c)) (hc : c ≤ E+F)
    (hi : W.coeff i ≠ 0) (hi' : F ≤ E+i) (hx : 0 < w 0) (hy : 0 < w 1)
    (hp : CornerBound w P E m)
    (hn : ∀ (z : K) (k q : ℕ), 0 < k → k ≤ m →
      (faceCol w (wt w (idx E m)) P).rootMultiplicity z = k →
      q ≤ d → (d+1)*k = (q+1)*m → k = m) : ∃ z : K, PureCorner w P E m z := by
  obtain ⟨z,k,q,hk,hkm,ho,hq,he⟩ := sharp h hz hm ht hj hc hi hi' hx hy hp
  have hv : idx E m ∈ P.support := by
    apply MvPolynomial.mem_support_iff.mpr
    change entry P E m ≠ 0
    rw [← slice_coeff,← ht,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr h.nonzero
  have htop := top_of_mem hp hv rfl
  have hf : (faceCol w (wt w (idx E m)) P).natDegree = m := by
    have lo := htop.faceCol_order hx.ne' hv rfl
    rw [idx_right] at lo
    obtain ⟨a,hD,_,hY⟩ := htop.faceCol_term hx.ne'
    have hh := h.height a hD
    rw [wt_axis,hY] at hh
    omega
  exact ⟨z,full_multiplicity (htop.faceCol_ne hx.ne') hf (ho.trans (hn z k q hk hkm ho hq he))⟩

end J2.MomentOrder
