module

public import J2.SevenNine.Even

/-! # The original bound at the zero section of the double cover -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c d e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

local notation "ω" => dir 2 1

theorem degree (hp : Bound ω P n) (j : ℕ) :
    (slice P j).natDegree ≤ (n-j)/2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [slice_coeff]
  by_contra hn
  have ht := hp _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at ht
  omega

def back (n : ℕ) (u : K[X]) (P : Plane K) (j : ℕ) :=
  X^(6*(n-j))*slice P j*u^j

theorem Limit.origin (h : Limit n u P) (hp : Bound ω P n) :
    (∑ j ∈ Finset.range (n+1), back n u P j).natDegree ≤ 6*n := by
  obtain ⟨A,B,hb,he⟩ := h
  have hm : rise u A = scaleY (X^6) (Twisted.moveBy u A) := by
    simp [rise,scaleY,Twisted.moveBy,moveY,subst_subst,subst_along,arg]
  have ha : Twisted.moveBy u A =
      ∑ j ∈ Finset.range (n+1), along (X^(6*(n-j))*slice P j)*y K^j := by
    apply scaleY_injective (pow_ne_zero 6 X_ne_zero)
    rw [← hm,he]
    apply slice_ext
    intro i
    rw [slice_x_pow_mul,slice_scaleY]
    have hs {ι : Type} (s : Finset ι) (f : ι → Plane K) :
        slice (∑ t ∈ s, f t) i = ∑ t ∈ s, slice (f t) i := by
      simp only [slice,stripe,map_sum]
    rw [hs]
    simp only [slice_along_term,Finset.sum_ite_eq',Finset.mem_range]
    split
    · rw [← pow_mul,← mul_assoc,← pow_add,show 6*i+6*(n-i) = 6*n by omega]
    have ht : Bound (axis 1) P n := by
      intro d hd
      have := hp _ hd
      rw [wt_dir] at this
      rw [wt_axis]; omega
    rw [ht.slice_zero (by omega),mul_zero,mul_zero]
  have hz : slice A 0 = ∑ j ∈ Finset.range (n+1), back n u P j := by
    have hw : A = subst (x K) (y K+along u) (Twisted.moveBy u A) := by
      simp [Twisted.moveBy,moveY,subst_subst,subst_along]
    rw [hw,ha,map_sum]
    have hs {ι : Type} (s : Finset ι) (f : ι → Plane K) :
        slice (∑ t ∈ s, f t) 0 = ∑ t ∈ s, slice (f t) 0 := by
      simp only [slice,stripe,map_sum]
    rw [hs]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,map_pow,subst_along,subst_y,slice_along_mul,back]
    have hy : slice (y K) 0 = 0 := by simpa using slice_y_pow (K := K) 1 0
    congr 1
    clear ‹j ∈ _›
    induction j with
    | zero => simpa using slice_y_pow (K := K) 0 0
    | succ j ih =>
      rw [pow_succ,slice_mul,Finset.sum_range_one,ih,slice_add,hy,slice_along]
      simp [pow_succ]
  rw [← hz,← pair_even A B]
  rw [← show dir 1 1 = ordinary by funext i; simp [dir,ordinary]] at hb
  exact hb.slice_degree (by simp)

theorem Limit.short (h : Limit n u P) (hp : Bound ω P n) (hu : u.natDegree ≤ 5)
    (hi : 0 < i) (hk : k ≤ n+1) (ht : n < 3*k+2*i) :
    ∑ j ∈ Finset.range k, (slice P j*u^j).coeff (6*j+i) = 0 := by
  have h₀ := coeff_eq_zero_of_natDegree_lt
    ((h.origin hp).trans_lt (Nat.lt_add_of_pos_right hi))
  rw [finsetSum_coeff] at h₀
  have he (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      (back n u P j).coeff (6*n+i) = (slice P j*u^j).coeff (6*j+i) := by
    rw [Finset.mem_range] at hj
    rw [back,mul_assoc,coeff_X_pow_mul',ite_eq_left (by omega),
      show 6*n+i-6*(n-j) = 6*j+i by omega]
  rw [Finset.sum_congr rfl he] at h₀
  refine Eq.trans (Finset.sum_subset (Finset.range_mono hk) ?_) h₀
  intro j hj hn
  rw [Finset.mem_range] at hj hn
  apply coeff_eq_zero_of_natDegree_lt
  have hm := natDegree_mul_le (p := slice P j) (q := u^j)
  have ht' := (natDegree_pow_le (p := u) (n := j)).trans (Nat.mul_le_mul_left j hu)
  have hd := degree hp j
  omega

theorem Limit.two (h : Limit n u P) (hp : Bound ω P n) (hu : u.natDegree ≤ 5)
    (hi : 0 < i) (hn : 1 ≤ n) (ht : n < 6+2*i) :
    entry P i 0 + (slice P 1*u).coeff (6+i) = 0 := by
  simpa [Finset.sum_range_succ,slice_coeff] using h.short hp hu hi
    (k := 2) (by omega) ht

end J2.SevenNine
