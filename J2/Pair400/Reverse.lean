module

public import J2.Pair400.Clear
public import J2.Residue.Piece
public import J2.Residue.LinearWeight

/-! # 双端清分母后的反转与无穷远处的阶 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open Light
variable {A D : ℤ}

theorem slice_term {v : Exponent} (hv : v ∈ P.support) :
    (slice P (v 1)).coeff (v 0) ≠ 0 := by
  rw [slice_coeff,entry,idx_eta]
  exact MvPolynomial.mem_support_iff.mp hv

theorem degree_bound (h : Bound (dir 1 D) P A) (hu : slice P j ≠ 0) :
    ((slice P j).natDegree:ℤ)+j*D ≤ A := by
  have hn : (slice P j).coeff (slice P j).natDegree ≠ 0 := by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hu
  rw [slice_coeff] at hn
  have hh := h _ (MvPolynomial.mem_support_iff.mpr hn)
  simpa only [wt_idx,mul_one,dir_one,dir_zero] using hh

theorem Raised.weight (h : Raised f n P R) (hd : f.natDegree = 1)
    (hp : Bound (dir 1 4) P A) : Bound (dir 1 9) R (n+A) := by
  intro v hv
  have hh := slice_term hv
  have hR : slice R (v 1) ≠ 0 := fun e => hh (by rw [e,coeff_zero])
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  have he := h.slices (v 1)
  have hn : slice P (v 1) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hf)) hR he
  have he' := congrArg natDegree he
  rw [natDegree_mul (pow_ne_zero _ (pow_ne_zero _ hf)) hR,natDegree_mul (pow_ne_zero _ hf) hn,
    natDegree_pow,natDegree_pow,natDegree_pow,hd] at he'
  have := degree_bound hp hn
  have := le_natDegree_of_ne_zero hh
  rw [wt_dir]
  omega

theorem Raised.inward_bound {a b : ℤ} (h : Raised f n P R) (hf : f.eval 0 ≠ 0)
    (hb : 0 ≤ b) (hp : Bound (inward a b) P A) : Bound (inward a b) R A := by
  have hc : IsCoprime X f := by simpa using coprime_linear hf
  intro v hv
  rw [wt_inward]
  by_contra! hh
  have hd : X^(v 0+1) ∣ slice P (v 1) := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [slice_coeff]
    by_contra hn
    have := hp _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at this
    have h' := mul_le_mul_of_nonneg_left (show (j:ℤ) ≤ v 0 by omega) hb
    nlinarith
  have he : X^(v 0+1) ∣ slice R (v 1) := by
    apply (hc.pow (m := v 0+1) (n := 5*v 1)).dvd_of_dvd_mul_left
    rw [pow_mul,h.slices]
    exact dvd_mul_of_dvd_right hd _
  exact slice_term hv (X_pow_dvd_iff.mp he _ (by omega))

theorem Raised.deep (h : Raised f n P R) (hf : f.eval 0 ≠ 0) (hp : Deep l m P) :
    Deep l m R := h.inward_bound hf (by decide) hp

theorem reverse_factor (d : K) :
    reindex (dir 1 4) 1 1 (along (X-C d)) = along (1-C d*X) := by
  have hx : reindex (dir 1 4) 1 1 (x K) = 1 := reindex_x K _
  rw [map_sub,along_X,along_C,map_sub,hx,reindex_C]
  simp

theorem Raised.reverse (h : Raised (X-C d) n P R) (hp : Bound (dir 1 4) P A) :
    Raised (1-C d*X) n (reindex (dir 1 4) A 1 P) (reindex (dir 1 9) (n+A) 1 R) := by
  have hr := h.weight (natDegree_X_sub_C _) hp
  let w := dir 1 4
  let v := dir 1 9
  have hb : Bound w (along (X-C d)) 1 := along_degree (natDegree_X_sub_C d).le 4
  have hx : Bound w (x K) (v 0) := bound_x K _
  have hy : Bound w (along ((X-C d)^5)*y K) (v 1) := by
    rw [map_pow]; exact (hb.pow 5).mul (bound_y K w)
  have hsub := hr.reindex_subst hx hy (i := 1) (reindex_x K w)
  have hv : reindex w (v 1) 1 (along ((X-C d)^5)*y K) = along ((1-C d*X)^5)*y K := by
    have he : v 1 = (5:ℕ)*(1:ℤ)+w 1 := by decide
    rw [he,map_pow,(hb.pow 5).reindex_mul (bound_y K w),hb.reindex_pow]
    have hg := reindex_ypow K w 1
    simp only [Nat.cast_one,one_mul,pow_one] at hg
    rw [hg,show reindex w 1 1 (along (X-C d)) = _ from reverse_factor d,map_pow]
  rw [hv] at hsub
  rw [Raised,scaleY,← hsub,← scaleY,h,map_pow]
  have hmul := (hb.pow n).reindex_mul hp 1
  rw [hb.reindex_pow,show reindex w 1 1 (along (X-C d)) = _ from reverse_factor d,mul_one] at hmul
  rw [hmul,map_pow]

end J2.Pair400
