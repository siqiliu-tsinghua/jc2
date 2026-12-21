module

public import J2.Pair400.Depth

/-! # 只剩一次、二次项的误差由曲线上的两次取值消去 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open GD
variable {D A B L M : K[X]} {W : Plane K}
local notation "MC" => MvPolynomial.C

theorem rows_dvd (h : ∀ j, X^n ∣ slice P j) : x K^n ∣ P := by
  apply x_pow_dvd
  intro d hd
  by_contra! he
  have hz := X_pow_dvd_iff.mp (h (d 1)) (d 0) he
  rw [slice_coeff,entry,idx_eta] at hz
  exact MvPolynomial.mem_support_iff.mp hd hz

theorem dv_slice (h : x K^n ∣ P) (j : ℕ) : X^n ∣ slice P j := by
  obtain ⟨S,rfl⟩ := h
  rw [slice_x_pow_mul]
  exact dvd_mul_right ..

theorem dv_move (h : x K^n ∣ P) (D : K[X]) (j : ℕ) :
    X^n ∣ slice (translateY D P) j := by
  apply dv_slice
  obtain ⟨S,rfl⟩ := h
  rw [translateY,map_mul,map_pow,subst_x]
  exact dvd_mul_right ..

def short (f g : K[X]) : Plane K := along f*y K^1+along g*y K^2

theorem short_shift (D f g : K[X]) :
    slice (translateY D (short f g)) 0 = D*(f+D*g) ∧
    slice (translateY D (short f g)) 1 = f+2*D*g := by
  unfold short translateY
  simp only [map_add,map_mul,subst_y,subst_along,pow_one,sq,
    slice_add,slice_along_mul]
  norm_num [slice_mul,Finset.sum_range_succ,slice_add,slice_along,
    show slice (y K) 0 = 0 by simpa using slice_y_pow (K := K) 1 0,
    show slice (y K) 1 = 1 by simpa using slice_y_pow (K := K) 1 1]
  constructor <;> ring

theorem dv_short (hd : D.eval 0 ≠ 0)
    (h₀ : X^n ∣ slice (translateY D P) 0) (h₁ : X^n ∣ slice (translateY D P) 1)
    (h : ∀ j, j ≠ 1 → j ≠ 2 → X^n ∣ slice P j) : x K^n ∣ P := by
  let f := slice P 1
  let g := slice P 2
  have he : x K^n ∣ P-short f g := by
    apply rows_dvd
    intro j
    rw [slice_sub,short,slice_add,slice_along_mul,slice_along_mul,slice_y_pow,slice_y_pow]
    split_ifs with hj hk hk
    · omega
    · subst j; simp [f]
    · subst j; simp [g]
    simp [h j (by omega) (by omega)]
  have ht (j : ℕ) (hj : X^n ∣ slice (translateY D P) j) :
      X^n ∣ slice (translateY D (short f g)) j := by
    have hv := dv_move he D j
    rw [map_sub,slice_sub] at hv
    simpa using dvd_sub hj hv
  have hu := ht 0 h₀
  have hv := ht 1 h₁
  rw [(short_shift D f g).1,xpow_cancel hd] at hu
  rw [(short_shift D f g).2] at hv
  have hg : X^n ∣ g := by
    apply (xpow_cancel hd).mp
    convert dvd_sub hv hu using 1
    ring
  have hf : X^n ∣ f := by simpa using dvd_sub hu (dvd_mul_of_dvd_right hg D)
  apply rows_dvd
  intro j
  by_cases hj : j = 1
  · exact hj.symm ▸ hf
  by_cases hk : j = 2
  · exact hk.symm ▸ hg
  exact h j hj hk
end J2.Pair400
