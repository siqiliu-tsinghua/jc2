module

public import J2.TripleSpectrum.Scale

/-! # Lifting a finite quotient through the substitution x ↦ x F(Y) -/

@[expose] public section
noncomputable section
namespace J2.TripleSpectrum
open Polynomial Residue

open Exchange

variable {K : Type*} [Field K] {A B P Q R U V G W H : Plane K} {D L F T S : K[X]}
    {r s i j k a b n m : ℕ} {c d u v w z J : K}

/-- A quotient of relative weight d has polynomial terms through
coefficient d. Lift precisely these terms through x ↦ x F. -/
def trunc (F : K[X]) (d : ℕ) (W : Plane K) :=
  ∑ i ∈ Finset.range (d+1), x K^i*vertical (F^(d-i)*coeffX W i)

theorem cut (F : K[X]) (d : ℕ) (W : Plane K) :
    ∃ T, scale 1 F (trunc F d W) = vertical F^d*T ∧
      x K^(d+1) ∣ W-T ∧ coeffX T (d+1) = 0 := by
  let T := trunc (1:K[X]) d W
  have ht (j : ℕ) : coeffX T j = if j ≤ d then coeffX W j else 0 := by
    unfold T trunc
    rw [coeffX_sum]
    by_cases hj : j ≤ d
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)),
        coeffX_x_vertical,ite_eq_left rfl,one_pow,one_mul,ite_eq_left hj]
      intro i _ hi
      rw [coeffX_x_vertical,ite_eq_right (Ne.symm hi)]
    rw [ite_eq_right hj]
    exact Finset.sum_eq_zero (fun i hi => by
      rw [Finset.mem_range] at hi
      rw [coeffX_x_vertical,ite_eq_right (by omega)])
  refine ⟨T,?_,?_,by rw [ht,ite_eq_right (by omega)]⟩
  · unfold T trunc
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have he := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [term,one_mul,← mul_assoc,← pow_add,Nat.add_sub_of_le he]
    simp only [one_pow,one_mul,map_mul,map_pow]
    ring
  refine dvd_raise (m := 0) (by simp) (by omega) ?_
  intro i _ hi _ hn
  exact hn (by rw [coeffX_sub,ht,ite_eq_left (by omega),sub_self])

theorem scale_read (he : scale 1 F P = vertical F^m*U) :
    F^i*coeffX P i = F^m*coeffX U i := by
  have h := Exchange.row (by decide : 0 < 1) F P i
  rw [one_mul,he,← map_pow,coeffX_vertical_mul] at h
  exact h.symm

theorem pullback (hF : F ≠ 0) (he : scale 1 F P = vertical F^m*U) (hi : n ≤ m)
    (hd : x K^n ∣ U) :
    ∃ R, P = x K^n*R ∧ border R = F^(m-n)*coeffX U n := by
  have hh (i : ℕ) (hi : i ≤ m) : coeffX P i = F^(m-i)*coeffX U i := by
    apply mul_left_cancel₀ (pow_ne_zero _ hF)
    rw [scale_read he,← mul_assoc,← pow_add,Nat.add_sub_of_le hi]
  have hl : x K^n ∣ P := by
    refine dvd_raise (m := 0) (by simp) (by omega) ?_
    intro i _ hi _ hn
    exact hn (by rw [hh i (by omega),coeffX_vanish hd hi,mul_zero])
  obtain ⟨R,hR⟩ := hl
  refine ⟨R,hR,?_⟩
  rw [← hh _ hi,hR,coeffX_of_pad]

theorem quotient (h : Scaled F m P U) (hq : Scaled F (m+k) Q V)
    (hv : x K^(k+2) ∣ V-U*W) (hm : 0 < m) :
    ∃ L R, Q-P*L = x K^(k+1)*R ∧ border R = F^(m-1)*coeffX W (k+1) := by
  obtain ⟨T,ht,hd,hz⟩ := cut F k W
  have he : scale 1 F (Q-P*trunc F k W) = vertical F^(m+k)*(V-U*T) := by
    rw [map_sub,map_mul,h.eqn,hq.eqn,ht,pow_add]
    ring
  obtain ⟨D,hD⟩ := hd
  have hr : V-U*T = V-U*W+x K^(k+1)*(U*D) := by linear_combination U*hD
  have hh : x K^(k+1) ∣ V-U*T := by
    rw [hr]
    exact dvd_add ((pow_dvd_pow _ (by omega)).trans hv) (dvd_mul_right _ _)
  obtain ⟨R,hR,hB⟩ := pullback h.ne he (by omega) hh
  refine ⟨_,R,hR,?_⟩
  have hx := congrArg (coeffX · (k+1)) hD
  rw [coeffX_sub,hz,sub_zero,coeffX_of_pad] at hx
  rw [hB,hr,coeffX_add,coeffX_vanish hv (by omega),zero_add,coeffX_of_pad,map_mul,h.unit,
    one_mul,hx,show m+k-(k+1) = m-1 by omega]

end J2.TripleSpectrum
