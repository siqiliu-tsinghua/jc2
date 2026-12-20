module

public import J2.ThreeEightyNine.FiveSix
import J2.Transfer.Swap

/-! # Returning the central point of the reversed pair to the orbit chart -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ}

namespace Five

theorem axis_top (g : Five P Q R T f J A) : Top (axis 0) Q 18 := by
  have hv : idx 12 6 ∈ P.support := g.toThree.vertex (by decide : 6+6*(5*2)=66)
  have hn : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨_,hv⟩
  have hm : Q ≠ 0 := by
    have hh := g.second
    intro he
    rw [he,map_zero] at hh
    exact pow_ne_zero _ g.monic.ne_zero hh.symm
  obtain ⟨L,ht⟩ := top_exists (dir 200 1) hn
  obtain ⟨D,hu⟩ := top_exists (dir 200 1) hm
  have hs := ht.bound _ hv
  rw [wt_dir,idx_left,idx_right] at hs
  have he := g.toBoard.orders.1 (by decide) (by rw [dir_zero]; omega) ht hu
  rw [dir_zero] at he
  obtain ⟨d,hd,hw,_⟩ := hu.faceCol_term (by decide)
  have hx : Bound (axis 0) Q 18 := g.toThree.right_bound
  have hy : Bound (dir 1 4) Q 396 := g.table.second
  have hh := hx d hd
  have hj := hy d hd
  rw [wt_dir] at hw hj
  rw [wt_axis] at hh
  exact top_of_mem hx hd (by rw [wt_axis]; omega)

theorem reversed (g : Five P Q R T f J A) :
    ∃ z : K, Bound (inward 1 1) (center z (reindex (axis 0) 12 1 P)) (-6) := by
  have hv : idx 12 6 ∈ P.support := g.toThree.vertex (by decide : 6+6*(5*2)=66)
  have hp : Bound (axis 0) P 12 := g.toThree.horizontal
  have hq := g.axis_top
  have ht := top_of_mem hp hv (by simp [wt_idx,axis])
  have hw : inward 0 (-1) = axis 0 := by funext i; fin_cases i <;> simp [axis]
  have hj : localJac 6 9 P Q = MvPolynomial.C J*x K^13 := g.equation
  have hd := inward_source (show Bound (inward 0 (-1)) P 12 by rwa [hw])
    (show Bound (inward 0 (-1)) Q 18 by rw [hw]; exact hq.bound) hj
  rw [hw] at hd
  refine Six.center_bound hd (mul_ne_zero (by simp) g.jn) ?_ ?_
  · rw [hp.border_reindex]
    change (faceCol (axis 0) 12 P).natDegree = 6
    have hl := ht.faceCol_order (by decide) hv (by simp [wt_idx,axis])
    obtain ⟨d,hm,he,hh⟩ := ht.faceCol_term (by decide)
    have hb : Bound (dir 5 1) P 66 := g.split.level
    have h := hb _ hm
    rw [wt_dir,hh] at h
    rw [wt_axis] at he
    rw [idx_right] at hl
    omega
  · rw [hq.bound.border_reindex]
    exact hq.faceCol_ne (by decide)

omit [CharZero K] [IsAlgClosed K] in
private theorem twice (hp : Bound (axis 0) P 12) :
    reindex (dir (-5) 1) 6 1 (reindex (axis 0) 12 1 P) = left5 P := by
  unfold left5
  rw [P.as_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have h := hp d hd
  rw [wt_axis] at h
  rw [reindex_monomial,reindex_monomial,reindex_monomial,wt_axis,wt_dir,wt_dir,
    idx_left,idx_right]
  congr 3
  omega

theorem central (g : Five P Q R T f J A) :
    ∃ z : K, Bound (inward 6 1) (subst (x K) (shiftY 1 z) (left5 P)) (-36) := by
  obtain ⟨z,hz⟩ := g.reversed
  let w := dir (-5) 1
  have hp : Bound (axis 0) P 12 := g.toThree.horizontal
  have hb : Bound w (reindex (axis 0) 12 1 P) 6 := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := reindex_hit hd
    have h := (show Bound (dir 5 1) P 66 from g.split.level) _ he
    rw [wt_dir] at h
    unfold w
    rw [wt_dir,wt_axis,idx_left,idx_right]
    omega
  have he := hb.reindex_subst (bound_x K w) (bound_center (by decide) z) (reindex_x K w)
  have hy : reindex w (w 1) 1 (y K) = y K := by simpa using reindex_ypow K w 1
  have ht : reindex w (w 1) 1 (y K + MvPolynomial.C z) = shiftY 1 z := by
    rw [map_add,hy,reindex_C]; rfl
  unfold w at he ht
  rw [ht,twice hp] at he
  refine ⟨z,?_⟩
  rw [← he]
  intro d hd
  obtain ⟨e,he',rfl⟩ := reindex_hit hd
  have h := hz _ he'
  rw [wt_inward] at h
  rw [wt_inward,idx_left,idx_right,wt_dir]
  omega

end Five

end J2.ThreeEightyNine.Eights
