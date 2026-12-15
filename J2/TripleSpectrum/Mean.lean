module

public import J2.TripleSpectrum.Truncate

/-! # The first nonpolynomial coefficient is affine on the three roots -/

@[expose] public section
noncomputable section
namespace J2.TripleSpectrum
open Polynomial Residue

variable {K : Type*} [Field K] {A B P Q R U V G W H : Plane K} {D L F T S : K[X]}
    {r s i j k a b n m : ℕ} {c d u v w z J : K}

def Mean (z : K) (F : K[X]) := F.eval z+F.eval (-z) = 2*F.eval 0

theorem linear (hd : T.natDegree ≤ 1) (z : K) : Mean z T := by
  rw [Mean,eq_X_add_C_of_natDegree_le_one hd]
  simp only [eval_add,eval_mul,eval_X,eval_C]
  ring

theorem reduce {R₀ : K[X]} (hm : 0 < m) (hr : R₀.degree < ↑(m*3:ℕ))
    (hz : R₀.coeff (m*3-1) = 0)
    (hd : cubic z^m ∣ cubic z^(m-1)*F-R₀) : Mean z F := by
  obtain ⟨g,hg⟩ := hd
  rw [← Nat.sub_add_cancel hm, pow_succ] at hg
  rw [Nat.add_sub_cancel] at hg
  have he : R₀ = cubic z^(m-1)*(F-cubic z*g) := by linear_combination -hg
  have hl : (F-cubic z*g).natDegree ≤ 1 := by
    by_cases hn : F-cubic z*g = 0
    · rw [hn,natDegree_zero]; omega
    have hi := pow_ne_zero (m-1) (monic z).ne_zero
    have hne : R₀ ≠ 0 := he.trans_ne (mul_ne_zero hi hn)
    have hb := (natDegree_lt_iff_degree_lt hne).mpr hr
    have hc : R₀.natDegree ≠ m*3-1 := by
      intro h
      rw [← h,coeff_natDegree] at hz
      exact leadingCoeff_ne_zero.mpr hne hz
    rw [he,natDegree_mul hi hn,natDegree_pow,degree] at hc hb
    omega
  simpa [Mean,cubic] using linear hl z

theorem mean (h : Scaled (cubic z) m P U) (hq : Scaled (cubic z) (m+k) Q V)
    (hv : x K^(k+2) ∣ V-U*W) (hm : 0 < m)
    (hi : AtIndex P Q (m*3) 128 (k+1) 0) (hk : k+1 < 128) :
    Mean z (coeffX W (k+1)) := by
  obtain ⟨L,R,hL,hR⟩ := quotient h hq hv hm
  obtain ⟨B,T,ht,he⟩ := hi
  obtain ⟨p,_,_,_,hd,hc,hdiv⟩ := ht.lead_coeff hk
    (by rw [h.base,natDegree_pow,degree]) (by rw [h.base]; exact pow_ne_zero _ h.ne) hL
  rw [h.base,hR] at hdiv
  exact reduce hm hd (by rw [hc,he,zero_mul]) hdiv

theorem Scaled.square (h : Scaled F 3 A U) : Scaled F 6 (A^2) (U^2) := by
  refine ⟨h.ne,?_,?_⟩
  · rw [map_pow,h.base,← pow_mul]
  rw [map_pow,h.eqn,mul_pow,← pow_mul]

theorem partial_inverse (h : border U = 1) (V : Plane K) (n : ℕ) :
    ∃ W, x K^n ∣ V-U*W := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨W,R,hR⟩ := ih
    have hx : x K ∣ R-U*R := x_dvd (by simp [h])
    refine ⟨W+x K^n*R,?_⟩
    rw [pow_succ]
    convert mul_dvd_mul_left (x K^n) hx using 1
    linear_combination hR

end J2.TripleSpectrum
