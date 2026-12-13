module

public import J2.Eleven.Read

/-! # The first rows of a wide table

In the first n rows the new vertical exponents 3n-i are strictly
positive. Truncation of larger i is harmless only in those rows.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Conjugate
open Eleven Residue

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {n m l k i j : ℕ}
  {d e : Exponent} {J c z : K} {f : Polynomial K}

def height (n : ℕ) (d : Exponent) := 4*d 0+d 1-11*n
def atIndex (n : ℕ) (d : Exponent) := idx (height n d) (3*n-d 0)

def project (n : ℕ) : Plane K →ₗ[K] Plane K :=
  (Finsupp.lsum K (fun d : Exponent => monomial (atIndex n d))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem project_term (n : ℕ) (d : Exponent) (c : K) :
    project n (monomial d c) = monomial (atIndex n d) c := by
  unfold project
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,AddMonoidAlgebra.coeffLinearEquiv_apply]
  change (Finsupp.lsum K _) (Finsupp.single d c) = _
  rw [Finsupp.lsum_single]

theorem project_hit (h : d ∈ (project n P).support) :
    ∃ e ∈ P.support, d = atIndex n e := by
  by_contra! he
  apply mem_support_iff.mp h
  rw [P.as_sum,map_sum,coeff_sum]
  apply Finset.sum_eq_zero
  intro e hd
  rw [project_term,coeff_monomial,ite_eq_right (Ne.symm (he _ hd))]

theorem project_bound (P : Plane K) (n : ℕ) : Bound (axis 1) (project n P) (↑(3*n:ℕ)) := by
  intro d hd
  obtain ⟨e,_,rfl⟩ := project_hit hd
  rw [wt_axis,atIndex,idx_right]
  omega

theorem project_vanish (P : Plane K) (hi : i < n) :
    (coeffX (project n P) i).coeff 0 = 0 := by
  rw [coeffX_coeff]
  by_contra he
  obtain ⟨d,_,ht⟩ := project_hit (mem_support_iff.mpr he)
  rw [atIndex,height,idx_eq_iff] at ht
  omega

theorem project_degree {β : K} (hn : 0 < n) (h : Bound (inward 1 4) P (-↑(11*n:ℕ)))
    (hp : border P = (Polynomial.X^11*(Polynomial.X-Polynomial.C β))^n) (hb : β ≠ 0) :
    (border (project n P)).natDegree = 3*n := by
  have he : (border (project n P)).coeff (3*n) = (border P).coeff (11*n) := by
    rw [border_coeff,border_coeff]
    conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
    conv_rhs => rw [P.as_sum,coeff_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hl := h _ hd
    rw [wt_inward] at hl
    have ht : atIndex n d = idx 0 (3*n) ↔ d = idx 0 (11*n) := by
      rw [atIndex,height,idx_eq_iff]
      constructor
      · intro h
        exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
      · rintro rfl
        simp
    rw [project_term,coeff_monomial,coeff_monomial]
    simp only [ht]
  apply le_antisymm (by simpa using (project_bound P n).horizontal_degree 0)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [he,← zero_add (11*n),hp,mul_pow,← pow_mul,Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_zero_eq_eval_zero]
  simp [hb]

def logJac (E F : ℤ) (P Q : Plane K) := y K*localJac E F P Q

def det (E F : ℤ) (d e : Exponent) : ℤ :=
  (E-d 0)*e 1-d 1*(F-e 0)

theorem logJac_term (E F : ℤ) (d e : Exponent) (a b : K) :
    logJac E F (monomial d a) (monomial e b) =
    (↑(det E F d e):Plane K)*monomial (d+e) (a*b) := by
  rw [logJac,localJac,mul_sub,mul_left_comm (y K),← mul_assoc (y K),radial,radial,
    x,y,X_mul_pderiv_monomial,X_mul_pderiv_monomial,X_mul_pderiv_monomial,
    X_mul_pderiv_monomial,← monomial_mul_monomial,det]
  simp only [nsmul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  ring

theorem project_scale (n : ℕ) (k : ℤ) (P : Plane K) :
    project n ((k:Plane K)*P) = (k:Plane K)*project n P := by
  rw [← zsmul_eq_mul,map_zsmul,zsmul_eq_mul]

theorem angle_det (hd : 11*n ≤ 4*d 0+d 1) (he : 11*m ≤ 4*e 0+e 1)
    (hi : d 0 ≤ 3*n) (hj : e 0 ≤ 3*m) :
    det n m (atIndex n d) (atIndex m e) = det (3*n) (3*m) d e := by
  simp only [det,atIndex,idx_left,idx_right,height,Nat.cast_sub hi,Nat.cast_sub hj,
    Nat.cast_sub hd,Nat.cast_sub he,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem height_sum (hd : 11*n ≤ 4*d 0+d 1) (he : 11*m ≤ 4*e 0+e 1) :
    height (n+m) (d+e) = height n d+height m e := by
  simp only [height,Finsupp.add_apply]
  omega

theorem project_local_term (hd : 11*n ≤ 4*d 0+d 1) (he : 11*m ≤ 4*e 0+e 1)
    (hn : l ≤ n) (hm : l ≤ m) (a b : K) :
    x K^l ∣ logJac n m (project n (monomial d a)) (project m (monomial e b)) -
      project (n+m) (logJac (3*n) (3*m) (monomial d a) (monomial e b)) := by
  rw [project_term,project_term,logJac_term,logJac_term,project_scale,project_term]
  by_cases h : height n d+height m e < l
  · have hi : d 0 ≤ 3*n := by unfold height at h; omega
    have hj : e 0 ≤ 3*m := by unfold height at h; omega
    have hx : atIndex (n+m) (d+e) = atIndex n d+atIndex m e := by
      apply exp_ext <;> simp only [atIndex,idx_left,idx_right,Finsupp.add_apply,height_sum hd he]
      omega
    rw [angle_det hd he hi hj,hx,sub_self]
    exact dvd_zero _
  apply dvd_sub <;> apply dvd_mul_of_dvd_right <;> rw [monomial_pair] <;>
    apply dvd_mul_of_dvd_right <;> apply dvd_mul_of_dvd_left <;> apply pow_dvd_pow <;>
    simp only [atIndex,Finsupp.add_apply,idx_left,height_sum hd he] <;> omega

theorem logJac_sum_left {ι : Type*} (E F : ℤ) (s : Finset ι) (p : ι → Plane K) (Q : Plane K) :
    logJac E F (∑ i ∈ s, p i) Q = ∑ i ∈ s, logJac E F (p i) Q := by
  simp only [logJac,localJac,radial,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    Finset.sum_mul]

theorem logJac_sum_right {ι : Type*} (E F : ℤ) (s : Finset ι) (p : ι → Plane K) (Q : Plane K) :
    logJac E F Q (∑ i ∈ s, p i) = ∑ i ∈ s, logJac E F Q (p i) := by
  simp only [logJac,localJac,radial,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]

theorem project_local (hp : Bound (inward 1 4) P (-↑(11*n:ℕ)))
    (hq : Bound (inward 1 4) Q (-↑(11*m:ℕ))) (hn : l ≤ n) (hm : l ≤ m) :
    x K^l ∣ logJac n m (project n P) (project m Q) -
      project (n+m) (logJac (3*n) (3*m) P Q) := by
  rw [P.as_sum,map_sum,logJac_sum_left,logJac_sum_left,map_sum,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro d hd
  rw [Q.as_sum,map_sum,logJac_sum_right,logJac_sum_right,map_sum,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro e he
  have h₁ := hp _ hd
  have h₂ := hq _ he
  rw [wt_inward] at h₁ h₂
  exact project_local_term (by omega) (by omega) hn hm _ _

end J2.Conjugate
