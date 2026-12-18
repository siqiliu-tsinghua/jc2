module

public import J2.Orbit360.Contour
public import J2.Check.Local

/-! # Angular rows of the local bracket -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Residue

variable {K : Type*} [Field K] {P Q R B V H Z T U : Plane K}
    {a b m n i j k l t r N M : ℕ} {c v : K} {w : Weight} {e : ℤ}


theorem angular_radial (h : Bound (inward a b) P (-(m:ℤ))) (ha : 0 < a)
    (E : ℤ) (i j : ℕ) :
    entry (ang a b m (radial E P)) i j = ((E:K)-j)*entry (ang a b m P) i j := by
  by_cases hx : ∃ k, m+i = b*j+a*k
  · obtain ⟨k,hk⟩ := hx
    rw [ang_read (h.radial E) ha hk,ang_read h ha hk,Check.entry_radial]
  rw [not_ne_iff.mp (mt (ang_hit (h.radial E)) hx),not_ne_iff.mp (mt (ang_hit h) hx),mul_zero]

theorem angular_euler (h : Bound (inward a b) P (-(m:ℤ))) (ha : 0 < a)
    (i j : ℕ) :
    (a:K)*entry (ang a b m (y K * MvPolynomial.pderiv 1 P)) i j =
      ((m:K)+i-b*j)*entry (ang a b m P) i j := by
  have hy : Bound (inward a b) (y K * MvPolynomial.pderiv 1 P) (-(m:ℤ)) :=
    ((bound_y K _).mul (h.partial 1)).mono (by omega)
  by_cases hx : ∃ k, m+i = b*j+a*k
  · obtain ⟨k,hk⟩ := hx
    rw [ang_read hy ha hk,ang_read h ha hk,y,Check.entry_euler,idx_right]
    have hv : (m:K)+i = b*j+a*k := by simpa using congrArg (Nat.cast (R := K)) hk
    rw [hv,add_sub_cancel_left,mul_assoc]
  rw [not_ne_iff.mp (mt (ang_hit hy) hx),not_ne_iff.mp (mt (ang_hit h) hx),mul_zero,mul_zero]

def bracket (m n b : ℕ) (E G : ℕ → ℕ → K) (i j : ℕ) : K :=
  ∑ k ∈ Finset.range (i+1), ∑ l ∈ Finset.range (j+1),
    ((6-(l:K))*((n:K)+↑(i-k:ℕ)-b*↑(j-l:ℕ))-
      (8-↑(j-l:ℕ))*((m:K)+k-b*l))*E k l*G (i-k) (j-l)

theorem angular_jac (hp : Bound (inward a b) P (-(m:ℤ)))
    (hq : Bound (inward a b) Q (-(n:ℤ))) (ha : 0 < a)
    (he : m+n = b*9+a) (hj : localJac 6 8 P Q = MvPolynomial.C c*x K^9) (i j : ℕ) :
    bracket m n b (entry (ang a b m P)) (entry (ang a b n Q)) i j =
      if i = 0 ∧ j = 9 then (a:K)*c else 0 := by
  have hv : ang a b (m+n) (y K*localJac 6 8 P Q) = MvPolynomial.C c*(x K^0*y K^9) := by
    have hx := reindex_term (inward a b) (-(↑(m+n:ℕ):ℤ)) 0 (idx 9 1) c
    rw [wt_inward,idx_left,idx_right,Nat.cast_one,mul_one,he,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,sub_self] at hx
    simp only [monomial_pair,idx_left,idx_right,pow_one,Int.toNat_zero] at hx
    rw [hj,mul_comm (y K),mul_assoc,ang,he,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact hx
  have hh : y K*localJac 6 8 P Q = radial 6 P*(y K*MvPolynomial.pderiv 1 Q)-
      (y K*MvPolynomial.pderiv 1 P)*radial 8 Q := by unfold localJac; ring
  have hs (U V : Plane K) : ang a b (m+n) (U-V) = ang a b (m+n) U-ang a b (m+n) V := map_sub ..
  have hP : Bound (inward a b) (y K * MvPolynomial.pderiv 1 P) (-(m:ℤ)) :=
    ((bound_y K _).mul (hp.partial 1)).mono (by omega)
  have hQ : Bound (inward a b) (y K * MvPolynomial.pderiv 1 Q) (-(n:ℤ)) :=
    ((bound_y K _).mul (hq.partial 1)).mono (by omega)
  rw [hh,hs,ang_mul (hp.radial _) hQ,ang_mul hP (hq.radial _)] at hv
  have hw := congrArg (fun R => (a:K)*entry R i j) hv
  rw [entry_monomial] at hw
  simp only [eq_comm (a := (0:ℕ)),eq_comm (a := (9:ℕ)),mul_ite,mul_zero] at hw
  simp only [entry_sub,entry_mul,← Finset.sum_sub_distrib,Finset.mul_sum] at hw
  rw [← hw]
  unfold bracket
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [angular_radial hp ha,angular_radial hq ha]
  norm_num only [Int.cast_ofNat]
  linear_combination
    (8-↑(j-l:ℕ))*entry (ang a b n Q) (i-k) (j-l)*angular_euler hp ha k l -
    (6-(l:K))*entry (ang a b m P) k l*angular_euler hq ha (i-k) (j-l)

end J2.Orbit360
