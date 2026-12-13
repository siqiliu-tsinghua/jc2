module

public import J2.Light.Duo

/-! # Long division with two simultaneous order conditions -/

@[expose] public section
noncomputable section
namespace J2.Light
open MvPolynomial Residue
variable {K : Type*} [Field K] {P Q S R : Plane K} {j k n i m e : ℕ}
  {f : Polynomial K} {d : Duo K}

theorem along_upper (f : Polynomial K) :
    Bound (dir 2 7) (along f) (2*f.natDegree) := by
  intro m hm
  have h₁ := along_bound f m hm
  have h₂ := along_degree (le_refl f.natDegree) 7 m hm
  rw [wt_axis] at h₁
  rw [wt_dir] at h₂ ⊢
  omega

theorem slice_upper {l : ℤ} (h : Bound (dir 2 7) P l)
    (he : slice P i = Polynomial.X^k*f) (hf : f ≠ 0) :
    2*(k+(f.natDegree:ℤ))+7*i ≤ l := by
  have hh : entry P (f.natDegree+k) i ≠ 0 := by
    rw [← slice_coeff,he,Polynomial.coeff_X_pow_mul,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  have ht := h _ (mem_support_iff.mpr hh)
  rw [wt_dir,idx_left,idx_right] at ht
  omega

theorem slice_bound {l : ℤ} (h : Bound (dir 2 7) P l)
    (he : l ≤ 2*m+7*i+1) : (slice P i).natDegree ≤ m := by
  by_cases hz : slice P i = 0
  · simp [hz]
  have := slice_upper (k := 0) (i := i) h (by simp) hz
  omega

structure Good (d : Duo K) (n : ℕ) (P : Plane K) : Prop where
  upper : Bound (dir 2 7) P (14*n)
  both : d.Both 6 (6*n) P

namespace Good

theorem sub (h : Good d n P) (g : Good d n Q) : Good d n (P-Q) :=
  ⟨h.upper.sub g.upper,h.both.sub g.both⟩

theorem pow (h : Good d 1 S) (j : ℕ) : Good d j (S^j) :=
  ⟨(h.upper.pow j).mono (by simp [mul_comm]),by simpa [mul_comm j 6] using h.both.pow j⟩

theorem step (h : Good d n R) (hs : Good d 1 S) (hm : MonicY S 2)
    (hj : n = j+k) (he : e ≤ 1) (hl : Low R (2*j+e+1)) :
    ∃ f : Polynomial K, (f = 0 ∨ 2*f.natDegree+7*e ≤ 2*k) ∧
      Good d n (R-x K^(6*k)*(along f*(y K^e*S^j))) ∧
      Low (R-x K^(6*k)*(along f*(y K^e*S^j))) (2*j+e) := by
  have hd := h.both.divide (m := j) (q := 6*k) (hl.mono (by omega)) (by omega)
  obtain ⟨T,ht⟩ := hd
  let f := slice T (2*j+e)
  have hf : slice R (2*j+e) = Polynomial.X^(6*k)*f := by rw [ht,slice_x_pow_mul]
  have hv : f = 0 ∨ 2*f.natDegree+7*e ≤ 2*k := by
    by_cases hz : f = 0
    · exact .inl hz
    have := slice_upper h.upper hf hz
    right; omega
  have hx : MonicY (y K^e*S^j) (2*j+e) := by
    have hy : MonicY (y K^e) e := ⟨bound_y_pow _ _,by simp [slice_y_pow]⟩
    rw [show 2*j+e = e+j*2 by omega]
    exact hy.mul (hm.pow j)
  refine ⟨f,hv,h.sub ⟨?_,?_⟩,?_⟩
  · rcases hv with hz|hd
    · rw [hz,map_zero,zero_mul,mul_zero]
      exact bound_zero _ _
    have hu := ((bound_x K (dir 2 7)).pow (6*k)).mul
      ((along_upper f).mul (((bound_y K (dir 2 7)).pow e).mul (hs.pow j).upper))
    exact hu.mono (by rw [dir_zero,dir_one]; omega)
  · have hu := ((hs.pow j).both.dvd (dvd_mul_of_dvd_right (dvd_mul_left _ (y K^e))
      (along f))).pad (6*k)
    rwa [show 6*k+6*j = 6*n by omega] at hu
  · have hb : Low (along f*(y K^e*S^j)) (2*j+e+1) :=
      ((along_bound f).mul hx.bound).mono (by omega)
    have hu : Bound (axis 1) (R-x K^(6*k)*(along f*(y K^e*S^j))) ↑(2*j+e:ℕ) :=
      (hl.sub (low_pad hb _)).mono (by omega)
    exact hu.drop_slice (by rw [slice_sub,hf,slice_x_pow_mul,slice_along_mul,hx.top,mul_one,sub_self])

theorem strip (h : Good d n R) (hs : Good d 1 S) (hm : MonicY S 2)
    (hj : n = j+k) (hl : Low R (2*j+2)) :
    ∃ (f g : Polynomial K) (T : Plane K), f.natDegree ≤ k ∧
      (g = 0 ∨ 2*g.natDegree+7 ≤ 2*k) ∧ Good d n T ∧ Low T (2*j) ∧
      R = x K^(6*k)*((along f+along g*y K)*S^j)+T := by
  obtain ⟨g,hg,h₁,l₁⟩ := h.step hs hm hj (e := 1) (by decide) hl
  obtain ⟨f,hf,h₂,l₂⟩ := h₁.step hs hm hj (e := 0) (by decide) l₁
  refine ⟨f,g,_,?_,by simpa using hg,h₂,l₂,?_⟩
  · rcases hf with h|h
    · simp [h]
    · omega
  · ring

theorem even (h : Good d n R) (hs : Good d 1 S) (hm : MonicY S 2)
    (hj : n = j+k) (hl : Low R (2*j+2)) (hk : k < 4) :
    ∃ (f : Polynomial K) (T : Plane K), f.natDegree ≤ k ∧ Good d n T ∧ Low T (2*j) ∧
      R = x K^(6*k)*along f*S^j+T := by
  obtain ⟨f,g,T,hf,hg,h₁,h₂,hh⟩ := h.strip hs hm hj hl
  have hz : g = 0 := hg.resolve_right (by omega)
  exact ⟨f,T,hf,h₁,h₂,by rw [hh,hz,map_zero,zero_mul,add_zero,mul_assoc]⟩

theorem fourth (h : Good d n R) (hs : Good d 1 S) (hm : MonicY S 2)
    (hj : n = j+4) (hl : Low R (2*j+2)) :
    ∃ (f : Polynomial K) (s : K) (T : Plane K), f.natDegree ≤ 4 ∧ Good d n T ∧ Low T (2*j) ∧
      R = x K^24*(along f+C s*y K)*S^j+T := by
  obtain ⟨f,g,T,hf,hg,h₁,h₂,hh⟩ := h.strip hs hm hj hl
  have hd : g.natDegree = 0 := by rcases hg with h|h; simp [h]; omega
  refine ⟨f,g.coeff 0,T,hf,h₁,h₂,?_⟩
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd,along_C] at hh
  rw [hh,mul_assoc]

end Good
theorem vanishes (h : Low P 0) : P = 0 := by
  apply slice_ext
  intro i
  rw [slice_zero,low_iff.mp h i (by omega)]

end J2.Light
