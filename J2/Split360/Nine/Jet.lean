module

public import J2.Split360.Nine.Reversed
public import J2.GD.Jet.Agree

/-! # The cubic root on the ramified chart -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}
open GD (Agree)


theorem slice_congr (h : x K^N ∣ P-Q) (j : ℕ) : Agree N (slice P j) (slice Q j) := by
  obtain ⟨R,hR⟩ := h
  unfold Agree
  rw [← slice_sub,hR,slice_x_pow_mul]
  exact dvd_mul_right ..

theorem agree_cancel (hf : f.eval 0 ≠ 0) (h : Agree N (f*p) (f*q)) : Agree N p q := by
  have hc : IsCoprime X f := by simpa using coprime_linear hf
  rw [GD.Agree,← mul_sub] at h
  exact hc.pow_left.dvd_of_dvd_mul_left h

theorem agree_power [CharZero K] (hm : 0<m) (hp : p.eval 0=1) (hq : q.eval 0=1)
    (h : Agree N (p^m) (q^m)) : Agree N p q := by
  rw [GD.Agree,← geom_sum₂_mul] at h
  have hc : IsCoprime X (∑ j ∈ Finset.range m, p^j*q^(m-1-j)) := by
    have hn : (∑ j ∈ Finset.range m, p^j*q^(m-1-j)).eval 0 ≠ 0 := by
      simp [eval_finsetSum,hp,hq,hm.ne']
    simpa using coprime_linear hn
  exact hc.pow_left.dvd_of_dvd_mul_left h

def rowAt (m : ℕ) (P : Plane K) (i : ℕ) := slice (root m (topY 30 P) 18) i

theorem rowAt_entry (m : ℕ) (P : Plane K) (i j : ℕ) :
    (rowAt m P i).coeff j=(term m 30 P j).coeff i := by
  rw [rowAt,term,slice_coeff,coeffX_coeff]

theorem rowAt_unit (h : MonicY P 30) (m : ℕ) : (rowAt m P 0).eval 0=1 := by
  rw [← coeff_zero_eq_eval_zero,rowAt_entry,term_zero h,coeff_one_zero]

theorem quad_degree (b : K) : (quad b).natDegree ≤ 2 := by
  exact (natDegree_sub_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans
    (natDegree_X_pow _).le))

variable [CharZero K]

theorem Angle.cubic (h : Angle P b) :
    Agree 18 (rowAt 3 P 0) (quad b^5) ∧
    Agree 18 (3*(rowAt 3 P 0)^2*rowAt 3 P 1) (slice (topY 30 P) 1) ∧
    Agree 18 (3*(rowAt 3 P 0)^2*rowAt 3 P 2 + 3*rowAt 3 P 0*rowAt 3 P 1^2)
      (slice (topY 30 P) 2) := by
  have he := root_pow (by decide : 0<3) (top_border h.monic) 18
  refine ⟨agree_power (m:=3) (by decide) (rowAt_unit h.monic 3) (by simp [quad]) ?_,?_,?_⟩
  · have hp := (slice_congr he 0).symm
    rw [h.base] at hp
    rw [← pow_mul,show 5*3=15 by decide]
    convert hp using 1
    simp [rowAt,pow_succ,slice_mul]
  · convert (slice_congr he 1).symm using 1
    simp only [rowAt,pow_succ,pow_zero,one_mul,slice_mul,Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num
    ring
  · convert (slice_congr he 2).symm using 1
    simp only [rowAt,pow_succ,pow_zero,one_mul,slice_mul,Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num
    ring

theorem Angle.square (h : Angle P b) : Agree 18 (rowAt 6 P 0^2) (quad b^5) := by
  refine GD.Agree.trans ?_ h.cubic.1
  convert (slice_congr (root_square (top_border h.monic)) 0).symm using 1
  simp [rowAt,pow_two,slice_mul]
  rfl

end J2.Split360.Nine
