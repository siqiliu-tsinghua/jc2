module

public import J2.Seven360.Double.Global

/-! # Construction of a polynomial table with all prescribed leading terms -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Minors

variable {W Y : ℕ → K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem cancel_order (ha : A ≠ 0) (hd : X^(A.natTrailingDegree+n) ∣ A*B) : X^n ∣ B := by
  by_cases hb : B = 0
  · rw [hb];exact dvd_zero _
  have hh := xt_of_dvd (mul_ne_zero ha hb) hd
  rw [natTrailingDegree_mul ha hb] at hh
  exact dvd_of_xt (by omega)

theorem degree_row (h : Prepared P Q f M J z w s A D L' W)
    (hj : j ≤ 12) (he : L' j*nodes s^pole j = E*(A*slice P 40)) : E.natDegree ≤ limit j := by
  by_cases hn : E = 0
  · simp [hn]
  have hp : slice P 40 ≠ 0 := fun ht => by have := h.top;simp [ht] at this
  have ha := mul_ne_zero h.nonzero hp
  have hg := left_ne_zero_of_mul (he.trans_ne (mul_ne_zero hn ha))
  have hd := congrArg natDegree he
  rw [natDegree_mul hg (pow_ne_zero _ (nodes_monic s).ne_zero),natDegree_pow,nodes_degree,h.tw,
    natDegree_mul hn ha,natDegree_mul h.nonzero hp,h.top] at hd
  obtain ⟨R,hr,hR⟩ := h.rows _ hj
  have hx : (slice R 39).coeff (L' j).natDegree ≠ 0 := by
    rw [show 39 = 40-1 by decide,hR,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hg
  have := growth hr h.height h.width h.top hx h.sites.source
  unfold limit
  omega

theorem assemble (h : Prepared P Q f M J z w s A D L' W) :
    ∃ Y u v β b, Global (nodes s) Y z w u v β b := by
  let H := A*slice P 40
  have hp : slice P 40 ≠ 0 := fun ht => by have := h.top;simp [ht] at this
  have ha : H ≠ 0 := mul_ne_zero h.nonzero hp
  let k := H.natTrailingDegree
  have hn : (slice P 40).eval 0 ≠ 0 := h.sites.monic_zero.trans_ne one_ne_zero
  obtain ⟨T,Y,t,_,hy⟩ := h.rows.jet h.height (by decide) hn (by omega : 0 < k+96)
  have hh (j : ℕ) (hj : j ≤ 12) : X^k ∣ L' j := by
    rw [← sub_add_cancel (L' j) (H*Y j)]
    exact dvd_add ((pow_dvd_pow X (by omega : k ≤ k+96)).trans (hy j hj))
      (dvd_mul_of_dvd_left (dvd_of_xt le_rfl) _)
  choose! B hB hw using fun (j : ℕ) (hj : j ≤ 12) =>
    h.finite.clear (h.agree j hj) hj ha (hh j hj)
  refine ⟨B,global_data h t (by omega) ?_ (fun j hj => degree_row h hj (hB j hj)) ?_ hw⟩
  · intro i hi
    apply cancel_order ha
    have he : H*(B i-nodes s^pole i*Y i) = nodes s^pole i*(L' i-H*Y i) := by
      unfold H
      linear_combination -(hB i hi)
    rw [he]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow X (by omega : k+8 ≤ k+96)).trans (hy i hi)) _
  have he := hB 0 (by decide)
  rw [h.vanish,zero_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_right ha

end Double

end J2.Seven360
