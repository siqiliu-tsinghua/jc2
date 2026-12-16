module

public import J2.SevenTen.Quotients

/-! # A polynomial coordinate system for the first three rows at the tenfold root -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Grid
open MvPolynomial

variable {K : Type*} [Field K] {P Q R A B : Plane K} {m l i j n t r s : ℕ}

abbrev Fits (P : Plane K) (m : ℕ) := Bound (inward 2 7) P (-(2*(m:ℤ)))

theorem Fits.lower (h : Fits P m) {d : Exponent} (hd : d ∈ P.support) :
    2*m ≤ 7*d 0 + 2*d 1 := by
  have he := h d hd
  rw [wt_inward] at he
  norm_num at he
  omega

theorem Fits.prod (h : Fits P m) (g : Fits Q l) : Fits (P*Q) (m+l) := by
  simpa only [Fits,Nat.cast_add,mul_add,neg_add] using h.mul g

theorem Fits.power (h : Fits P m) (k : ℕ) : Fits (P^k) (k*m) := by
  convert h.pow k using 1
  push_cast
  ring

/-- The new indices t,n satisfy i + 31t = 2n and j + 7n = m + 109t.
This unimodular substitution records W⁻⁷ without using Laurent series. -/
def index (m : ℕ) (d : Exponent) :=
  idx (7*d 0+2*d 1-2*m) (109*d 0+31*d 1-31*m)

def change (m : ℕ) : Plane K →ₗ[K] Plane K :=
  (Finsupp.lsum K (fun d : Exponent => monomial (index m d))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

def line (m t : ℕ) (P : Plane K) := coeffX (change m P) t

theorem change_monomial (m : ℕ) (d : Exponent) (c : K) :
    change m (monomial d c) = monomial (index m d) c := by
  unfold change
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,AddMonoidAlgebra.coeffLinearEquiv_apply]
  change (Finsupp.lsum K _) (Finsupp.single d c) = _
  rw [Finsupp.lsum_single]

theorem Fits.multiply (h : Fits P m) (g : Fits Q l) :
    change (m+l) (P*Q) = change m P * change l Q := by
  rw [P.as_sum,Q.as_sum,Finset.sum_mul,map_sum,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd' := h.lower hd
  have he' := g.lower he
  rw [monomial_mul_monomial,change_monomial,change_monomial,change_monomial,monomial_mul_monomial]
  congr 2
  apply exp_ext <;> simp only [index,idx_left,idx_right,Finsupp.add_apply] <;> omega

theorem Fits.lines (h : Fits P m) (g : Fits Q l) (t : ℕ) :
    line (m+l) t (P*Q) = ∑ i ∈ Finset.range (t+1), line m i P * line l (t-i) Q := by
  simp only [line,h.multiply g,coeffX_mul]

theorem index_iff {d : Exponent} (h : 2*m ≤ 7*d 0 + 2*d 1) :
    index m d = idx t n ↔ d 0 + 31*t = 2*n ∧ d 1 + 7*n = m + 109*t := by
  rw [index,idx_eq_iff]
  omega

theorem Fits.read (h : Fits P m) (hi : i + 31*t = 2*n) (hj : j + 7*n = m + 109*t) :
    (line m t P).coeff n = entry P i j := by
  rw [line,coeffX_coeff,entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [change_monomial,coeff_monomial,coeff_monomial]
  have : d 0 + 31*t = 2*n ∧ d 1 + 7*n = m + 109*t ↔ d = idx i j := by
    constructor
    · intro hh
      exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
    · rintro rfl
      simp [hi,hj]
  simp only [index_iff (h.lower hd),this]

theorem Fits.support (h : Fits P m) (hc : (line m t P).coeff n ≠ 0) :
    31*t ≤ 2*n ∧ 7*n ≤ m + 109*t := by
  by_contra hn
  apply hc
  rw [line,coeffX_coeff,entry,P.as_sum,map_sum,coeff_sum]
  apply Finset.sum_eq_zero
  intro d hd
  rw [change_monomial,coeff_monomial,ite_eq_right (mt (index_iff (h.lower hd)).mp (by omega))]

theorem Fits.degree (h : Fits P m) (t : ℕ) :
    (line m t P).natDegree ≤ (m+109*t)/7 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  have := h.support hc
  omega

theorem Fits.dvd (h : Fits P m) (ht : 2*i ≤ 31*t+1) :
    Polynomial.X^i ∣ line m t P := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro n hn
  by_contra hc
  have := h.support hc
  omega

theorem Fits.equal (h : Fits P m) (g : Fits Q m) (he : x K^l ∣ P-Q)
    (ht : 2*r ≤ 31*t+l+1) : Polynomial.X^r ∣ line m t P - line m t Q := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro n hn
  rw [Polynomial.coeff_sub,sub_eq_zero]
  by_cases hc : 31*t ≤ 2*n ∧ 7*n ≤ m+109*t
  · have hi : 2*n-31*t + 31*t = 2*n := by omega
    have hj : m+109*t-7*n + 7*n = m+109*t := by omega
    rw [h.read hi hj,g.read hi hj]
    have := x_dvd_entry he (by omega : 2*n-31*t < l) (m+109*t-7*n)
    rwa [entry_sub,sub_eq_zero] at this
  exact (not_not.mp (mt h.support hc)).trans (not_not.mp (mt g.support hc)).symm

theorem Fits.row0 (h : Fits P m) (g : Fits Q l) :
    line (m+l) 0 (P*Q) = line m 0 P * line l 0 Q := by simp [h.lines g]

theorem Fits.row1 (h : Fits P m) (g : Fits Q l) :
    line (m+l) 1 (P*Q) = line m 0 P * line l 1 Q + line m 1 P * line l 0 Q := by
  rw [h.lines g]
  simp [Finset.sum_range_succ]

theorem Fits.row2 (h : Fits P m) (g : Fits Q l) :
    line (m+l) 2 (P*Q) =
      line m 0 P * line l 2 Q + line m 1 P * line l 1 Q + line m 2 P * line l 0 Q := by
  rw [h.lines g]
  simp [Finset.sum_range_succ]

theorem line_mono (a : K) (h : 7*i+2*j = 2*m + t) (h' : 109*i+31*j = 31*m+n) (r : ℕ) :
    line m r (C a * (x K^i*y K^j)) =
      if t = r then Polynomial.C a*Polynomial.X^n else 0 := by
  have he := monomial_pair (idx i j) a
  rw [idx_left,idx_right] at he
  ext b
  rw [← he,line,coeffX_coeff,entry,change_monomial,coeff_monomial,index,idx_left,idx_right,h,h']
  simp only [Nat.add_sub_cancel_left,idx_eq_iff]
  by_cases ht : t = r <;> simp [ht,eq_comm]

theorem fits_y (l : ℕ) : Fits (y K^l) l := by
  apply ((bound_y _ _).pow l).mono
  simp only [inward,dir]
  norm_num
  linarith

theorem line_y (l t : ℕ) : line l t (y K^l) = if 0 = t then 1 else 0 := by
  simpa using line_mono (m := l) (t := 0) (n := 0) (i := 0) (j := l)
    (1:K) (by omega) (by omega) t

end J2.SevenTen.Grid
