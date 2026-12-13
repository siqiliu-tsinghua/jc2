module

public import J2.Quintic.Shift
public import J2.Local.Grid

/-! # The exchange X ↦ Xᵈ g(Y) and its inverse on divisible rows -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {g : Polynomial K} {d i n k : ℕ}

theorem coeffX_ext (h : ∀ i, coeffX P i = coeffX Q i) : P = Q := by
  ext m
  have hu := congrArg (fun p : Polynomial K => p.coeff (m 1)) (h (m 0))
  simpa only [coeffX_coeff,entry,idx_eta] using hu

theorem monomial_vertical (m : Exponent) (c : K) :
    monomial m c = x K^m 0*vertical (Polynomial.C c*Polynomial.X^m 1) := by
  rw [monomial_pair,map_mul,map_pow,vertical_C,vertical_X]
  ring

theorem Grid.row_zero (h : Grid P 0 d 0) (hi : ¬ d ∣ i) : coeffX P i = 0 := by
  ext j
  rw [coeffX_coeff,Polynomial.coeff_zero]
  by_contra hn
  have ht := h _ (mem_support_iff.mpr hn)
  simp only [idx_left,Nat.cast_zero,zero_mul,sub_zero,Int.natCast_dvd_natCast] at ht
  exact hi ht

namespace Exchange

def scale (d : ℕ) (g : Polynomial K) := subst (x K^d*vertical g) (y K)

theorem term (d i : ℕ) (g p : Polynomial K) :
    scale d g (x K^i*vertical p) = x K^(d*i)*vertical (g^i*p) := by
  rw [scale,map_mul,map_pow,subst_x,subst_vertical,mul_pow,← pow_mul,map_mul,map_pow,mul_assoc]

theorem row (hd : 0 < d) (g : Polynomial K) (P : Plane K) (i : ℕ) :
    coeffX (scale d g P) (d*i) = g^i*coeffX P i := by
  rw [P.as_sum,map_sum,coeffX_sum,coeffX_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [monomial_vertical,term,coeffX_x_vertical,coeffX_x_vertical]
  simp only [Nat.mul_right_inj hd.ne']
  split
  · subst i; rfl
  · rw [mul_zero]

theorem missing (g : Polynomial K) (P : Plane K) (hi : ¬d ∣ i) :
    coeffX (scale d g P) i = 0 := by
  rw [P.as_sum,map_sum,coeffX_sum]
  apply Finset.sum_eq_zero
  intro m _
  rw [monomial_vertical,term,coeffX_x_vertical,ite_eq_right (fun he => hi ⟨_,he⟩)]

theorem injective (hd : 0 < d) (hg : g ≠ 0) : Function.Injective (scale d g) := by
  intro U V he
  apply coeffX_ext
  intro i
  apply mul_left_cancel₀ (pow_ne_zero i hg)
  rw [← row hd,← row hd,he]

theorem inverse (hd : 0 < d) (hg : g ≠ 0) (h : Grid P 0 d 0)
    (hb : Bound (axis 0) P (↑(d*n:ℕ))) (hr : ∀ i : ℕ, g^(i-k) ∣ coeffX P (d*i)) :
    ∃ T : Plane K, scale d g T = vertical g^k*P := by
  have hh (i : ℕ) : g^i ∣ g^k*coeffX P (d*i) :=
    dvd_trans (pow_dvd_pow g (show i ≤ k+(i-k) by omega)) (by
      rw [pow_add]
      exact mul_dvd_mul_left _ (hr i))
  choose q hq using hh
  refine ⟨∑ i ∈ Finset.range (n+1), x K^i*vertical (q i),?_⟩
  apply coeffX_ext
  intro t
  rw [← map_pow,coeffX_vertical_mul]
  by_cases ht : d ∣ t
  · obtain ⟨i,rfl⟩ := ht
    rw [row hd,coeffX_sum,Finset.sum_eq_single i]
    · rw [coeffX_x_vertical,ite_eq_left rfl,hq]
    · intro j _ hj
      rw [coeffX_x_vertical,ite_eq_right (Ne.symm hj)]
    · intro hi
      rw [coeffX_x_vertical,ite_eq_left rfl]
      have he := hq i
      have hn : n < i := by simp at hi; omega
      rw [hb.coeffX_zero (by exact_mod_cast Nat.mul_lt_mul_of_pos_left hn hd),mul_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hg)
  · rw [missing _ _ ht,h.row_zero ht,mul_zero]

end Exchange
end J2
