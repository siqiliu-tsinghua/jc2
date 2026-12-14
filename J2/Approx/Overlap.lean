module

public import J2.Residue.PowerEquality
public import J2.Approx.FoldLog

/-! # Uniqueness of monic power approximations on the common range of two charts -/

@[expose] public section
noncomputable section
namespace J2.Approx
open Residue

variable {K : Type*} [Field K] {P Q S T : Plane K} {γ m k n q r i u j : ℕ}

private theorem inside (hp : Level (dir 1 γ) P m) (he : entry P i j ≠ 0) :
    i+j*γ ≤ m*γ := by
  have ht := hp (idx i j) (MvPolynomial.mem_support_iff.mpr he)
  rw [wt_dir,idx_left,idx_right,dir_one,mul_one] at ht
  exact_mod_cast ht

/-- Cancel a factor with nonzero leading entry. A lower term of the
factor strictly decreases the sum of the two complementary indices. -/
private theorem cancel (hγ : 0 < γ) (hp : Level (dir 1 γ) P m)
    (ht : Level (dir 1 γ) T k) (hn : entry T 0 k ≠ 0)
    (hz : ∀ i u j : ℕ, i < q → u < r → i+u+j*γ = (k+m)*γ → entry (T*P) i j = 0)
    (hi : i < q) (hu : u < r) (he : i+u+j*γ = m*γ) : entry P i j = 0 := by
  induction hs : i+u using Nat.strong_induction_on generalizing i u j with
  | h s ih =>
    have h := hz i u (j+k) hi hu (by rw [Nat.add_mul,Nat.add_mul]; omega)
    have other (a b : ℕ) (ha : a ≤ i) (hb : b ≤ j+k) (hd : a ≠ 0 ∨ b ≠ k) :
        entry T a b * entry P (i-a) (j+k-b) = 0 := by
      by_contra hh
      have h₁ := inside ht (left_ne_zero_of_mul hh)
      have h₂ := inside hp (right_ne_zero_of_mul hh)
      have h₃ : b*γ < k*γ := by
        rcases hd with ha'|hb'
        · omega
        exact lt_of_le_of_ne (by omega) (fun he => hb' (Nat.eq_of_mul_eq_mul_right hγ he))
      rw [Nat.sub_mul,Nat.add_mul] at h₂
      have h₄ := Nat.mul_le_mul_right γ hb
      rw [Nat.add_mul] at h₄
      exact right_ne_zero_of_mul hh
        (ih (i-a+(u-(k*γ-(a+b*γ)))) (by omega) (i := i-a) (u := u-(k*γ-(a+b*γ)))
          (j := j+k-b) (by omega) (by omega) (by rw [Nat.sub_mul,Nat.add_mul]; omega) rfl)
    rw [entry_mul,Finset.sum_eq_single_of_mem 0 (by simp),
      Finset.sum_eq_single_of_mem k (by simp),Nat.sub_zero,Nat.add_sub_cancel] at h
    · exact (mul_eq_zero.mp h).resolve_left hn
    · intro b hb hb'
      exact other 0 b (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hb)) (Or.inr hb')
    · intro a ha ha'
      exact Finset.sum_eq_zero fun b hb => other a b
        (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) (Nat.le_of_lt_succ (Finset.mem_range.mp hb))
        (Or.inl ha')

private theorem cofactor (hγ : 0 < γ) (hp : Level (dir 1 γ) P m)
    (hq : Level (dir 1 γ) Q m) (hm : MonicY P m) (hn : MonicY Q m) (d : ℕ) :
    ∃ T, Level (dir 1 γ) T (d*m) ∧ slice T (d*m) = (d+1:ℕ) ∧
      T*(P-Q) = P^(d+1)-Q^(d+1) := by
  induction d with
  | zero =>
    refine ⟨1,?_,?_,by simp⟩
    · simpa [Level] using hp.pow 0
    · simpa using slice_y_pow (K := K) 0 0
  | succ d ih =>
    obtain ⟨T,ht,hs,he⟩ := ih
    have hv : Level (dir 1 γ) (Q^(d+1)) ((d+1)*m) := by
      unfold Level
      rw [Nat.cast_mul,mul_assoc]
      exact hq.pow _
    refine ⟨T*P+Q^(d+1),Bound.add ?_ hv,?_,?_⟩
    · rw [Nat.succ_mul,Nat.cast_add,add_mul]
      exact ht.mul hp
    · rw [slice_add,(hn.pow _).top,Nat.succ_mul,(ht.axis_of_level (by omega)).slice_mul hm.bound,
        hm.top,hs,mul_one,Nat.cast_succ,Nat.cast_succ,Nat.cast_succ]
    · linear_combination P*he

/-- Two finite approximations from opposite ends agree wherever both
orders apply. The common leading coefficient chooses the same root. -/
theorem overlap [CharZero K] (hγ : 0 < γ) (hn : 0 < n)
    (hp : Level (dir 1 γ) P (n*m)) (hs : Level (dir 1 γ) S m)
    (ht : Level (dir 1 γ) T m) (hS : MonicY S m) (hT : MonicY T m)
    (hd : x K^q ∣ P-S^n) (hd' : x K^r ∣ invert γ (n*m) P-T^n)
    (hi : i < q) (hu : u < r) (he : i+u+j*γ = m*γ) :
    entry S i j = entry T u j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let V := invert γ m T
  have hv : Level (dir 1 γ) V m := ht.invert_level
  obtain ⟨W,hw,hs',he'⟩ := cofactor hγ hs hv hS (hT.invert ht) d
  have hn' : entry W 0 (d*m) ≠ 0 := by
    rw [← slice_coeff,hs',← map_natCast (Polynomial.C : K →+* Polynomial K),Polynomial.coeff_C_zero]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hz (a b c : ℕ) (ha : a < q) (hb : b < r) (hc : a+b+c*γ = (d*m+m)*γ) :
      entry (W*(S-V)) a c = 0 := by
    have hh : (a:ℤ)+b+c*γ = ↑((d+1)*m:ℕ)*γ := by rw [Nat.succ_mul]; exact_mod_cast hc
    have hk := x_dvd_entry hd ha c
    have hj := x_dvd_entry hd' hb c
    rw [he',entry_sub,sub_eq_zero]
    rw [entry_sub,sub_eq_zero] at hk hj
    have hl : entry (V^(d+1)) a c = entry (T^(d+1)) b c := by
      have ht' := ht.pow (d+1)
      have he₀ : (b:ℤ)+a+c*γ = ↑(d+1:ℕ)*(↑m*dir 1 (γ:ℤ) 1) := by
        rw [dir_one,← mul_assoc,← Nat.cast_mul,add_comm (b:ℤ)]
        exact hh
      rw [← ht'.reindex_entry he₀,ht.reindex_pow]
      rfl
    rw [hl,← hj,← hk]
    exact (hp.reindex_entry hh).symm
  have ha := cancel hγ (hs.sub hv) hw hn' hz hi hu he
  rw [entry_sub,sub_eq_zero] at ha
  rw [ha]
  exact ht.reindex_entry (by rw [dir_one,add_comm (u:ℤ)]; exact_mod_cast he)

end J2.Approx
