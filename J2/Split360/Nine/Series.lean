module

public import J2.Split360.Nine.Root

/-! # The two root series used along the paired fibres -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem top_border (h : MonicY G n) : border (topY n G)=1 := by
  rw [← coeffX_zero,topRow h.bound (Nat.zero_add n),h.top]

theorem top_mul (hp : Bound (axis 1) P ↑m) (hq : Bound (axis 1) Q ↑n) :
    topY (m+n) (P*Q)=topY m P*topY n Q := by
  rw [topY,Nat.cast_add,hp.reindex_mul hq];rfl

theorem top_pow (hp : Bound (axis 1) P ↑m) (n : ℕ) :
    topY (n*m) (P^n)=topY m P^n := by
  rw [topY,Nat.cast_mul,hp.reindex_pow];rfl

theorem top_bound (h : Bound (dir 1 1) P ↑m) : Bound (mixed 1 1) (topY m P) 0 := by
  intro d hd
  rw [wt_mixed]
  have hn := MvPolynomial.mem_support_iff.mp hd
  rw [topY,P.as_sum,map_sum,MvPolynomial.coeff_sum] at hn
  obtain ⟨l,hl,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have ht := h l hl
  rw [wt_dir] at ht
  rw [reindex_monomial,MvPolynomial.coeff_monomial,wt_axis] at he
  split at he
  · subst d
    rw [idx_left,idx_right]
    omega
  · contradiction

theorem root_degree (h : Bound (dir 1 1) P ↑m) (r i : ℕ) :
    (coeffX (root r (topY m P) 18) i).natDegree ≤ i := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff,entry]
  by_contra hn
  have ht := root_bound (top_bound h) r 18 _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_mixed,idx_left,idx_right] at ht
  omega

variable [CharZero K]

theorem root_mul (hm : 0<m) (hp : border P=1) (hq : border Q=1) (n : ℕ) :
    x K^n ∣ root m (P*Q) n-root m P n*root m Q n := by
  have h : border (P*Q)=1 := by rw [map_mul,hp,hq,one_mul]
  apply root_unique hm (root_border h ..) (by rw [map_mul,root_border hp,root_border hq,one_mul])
  rw [mul_pow]
  convert dvd_sub (dvd_add ((root_pow hm hp n).mul_right Q)
    ((root_pow hm hq n).mul_left (root m P n^m))) (root_pow hm h n) using 1
  ring

theorem root_square (h : border P=1) :
    x K^18 ∣ root 3 P 18-root 6 P 18^2 := by
  apply root_unique (m:=3) (by decide) (root_border h ..) (by rw [map_pow,root_border h,one_pow])
  rw [← pow_mul,show 2*3=6 by decide]
  convert dvd_sub (root_pow (by decide : 0<6) h 18) (root_pow (by decide : 0<3) h 18) using 1
  ring

def Rows (b : K) (n : ℕ) (P : Plane K) := ∀ i : ℕ, i<n → Balanced b i (coeffX P i)

omit [CharZero K] in
theorem Rows.mul (hp : Rows b n P) (hq : Rows b n Q) : Rows b n (P*Q) := by
  intro i hi
  rw [coeffX_mul]
  apply Balanced.sum
  intro j hj
  rw [Finset.mem_range] at hj
  simpa [Nat.add_sub_of_le (by omega : j ≤ i)] using
    (hp j (by omega)).mul (hq (i-j) (by omega))

theorem finish_rows (h : MonicY G 36) (ha : Rows b 13 (root 6 (topY 36 G) 18))
    (hb : ∀ i : ℕ, 13 ≤ i → i < 18 → Balanced b i (coeffX (root 3 (topY 36 G) 18) i)) :
    Symmetric b G := by
  have hc := top_border h
  have hd : Rows b 18 (root 3 (topY 36 G) 18) := by
    intro i hi
    rcases lt_or_ge i 13 with he|he
    · rw [coeffX_eq (root_square hc) hi,pow_two]
      exact ha.mul ha i he
    exact hb i he hi
  intro i hi
  rw [← topRow h.bound (by omega : i+(36-i)=36),coeffX_eq (root_pow (by decide : 0<3) hc 18) hi,
    pow_succ,pow_two]
  exact (hd.mul hd).mul hd i hi

end J2.Split360.Nine
