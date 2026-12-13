module

public import J2.TwoSeven.Infinity

/-! # Matching the two finite centers and the jet at infinity -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open Polynomial Light

variable {K : Type*} [Field K] {p : Polynomial K} {P : Plane K}

theorem origin (hm : MonoAt (leading P) 112 16)
    (h : Deep 8 128 (translateY p (atInfinity 128 P))) : X ∣ p := by
  have he := h.coeff (i := 0) (by decide)
  have hd : P.totalDegree = 128 := hm.leading_degree
  have hdir : dir 1 1 = ordinary := by funext i; simp [dir,ordinary]
  have hb : border (atInfinity 128 P) = col (leading P) := by
    rw [atInfinity,hdir,← hd,(ordinary_bound P).border_reindex]
  obtain ⟨c,hc,hc'⟩ := hm
  rw [translateY,border_subst,hb,hc',map_mul,map_mul,map_pow,map_pow,col_C,col_x,col_y,
    map_add,border_y,border_along,coeff_zero_eq_eval_zero,eval_comp] at he
  simpa [X_dvd_iff,coeff_zero_eq_eval_zero,hc] using he

/-- The term of degree eight prescribes the second center. The constant
term prescribes the first. We keep seven Taylor coefficients at X = 1. -/
theorem interpolate (R : Polynomial K) (a b : K) :
    ∃ B : Polynomial K, B.eval 0 = b ∧ (B-C a*X^8).natDegree ≤ 7 ∧
      (X-1)^7 ∣ B-R := by
  let L : Polynomial K := X-1
  let W := R-C a*X^8
  let V := W %ₘ L^7
  have hl : L.Monic := by simpa [L] using monic_X_sub_C (1 : K)
  have hd : (L^7).natDegree = 7 := by
    rw [natDegree_pow]
    simpa [L] using natDegree_X_sub_C (1 : K)
  let c := V.eval 0-b
  refine ⟨C a*X^8 + (V+L^7*C c),?_,?_,C c - W /ₘ L^7,?_⟩
  · simp [L,c]
    ring
  · rw [add_sub_cancel_left]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_modByMonic_le W (hl.pow _)).trans hd.le
    · exact (natDegree_mul_le).trans (by rw [hd,natDegree_C])
  · change _ = L^7*_
    have he : V+L^7*(W /ₘ L^7) = R-C a*X^8 := modByMonic_add_div _ _
    linear_combination he

theorem reciprocal (t : K) :
    ∃ R : Polynomial K, X*R = C t⁻¹*((X-1)-(X-1)^7) := by
  have h : X ∣ C t⁻¹*((X-1)-(X-1)^7) := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    norm_num
  obtain ⟨R,hR⟩ := h
  exact ⟨R,hR.symm⟩

end J2.TwoSeven
