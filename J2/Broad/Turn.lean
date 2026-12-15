module

public import J2.Broad.Head
public import J2.Poles.MonicChart

/-! # Opening the second column of the 5/4 chart -/

@[expose] public section
noncomputable section
namespace J2.Broad
open Polynomial Residue CommonRow TwoRoots

variable {K : Type*} [Field K] {P Q U V T W H : Plane K}
    {f g p q : K[X]} {z J u L v c : K} {i j k d e n a b m : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

def turn (n : ℕ) (P : Plane K) :=
  reindex (dir (-1) 1) ↑n 1 P

open MvPolynomial in
theorem recover (h : Bound (dir (-1) 1) P ↑n) :
    zoom 1 1 (turn n P) = x K^n*P := by
  rw [turn,P.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have he := h d hd
  rw [wt_dir] at he
  rw [reindex_monomial,monomial_pair,monomial_pair,idx_left,idx_right,zoom,
    map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,mul_pow,pow_one,
    ← mul_assoc (x K ^ _),← pow_add]
  have hh : ((n:ℤ)-wt (dir (-1) 1) d).toNat+d 1 = n+d 0 := by
    rw [wt_dir]
    omega
  rw [hh,pow_add]
  ring

theorem turned (h : Eighteen.Slab 1 3 e P) (he : n = 3*e) :
    Starts (turn n P) n ∧ (border (turn n P)).natDegree = 2*n := by
  have hm : (6-1*3)*e = n := by omega
  have hs := h.side
  rw [Nat.cast_one,hm] at hs
  have h₀ : (border (turn n P)).coeff n ≠ 0 := by
    rw [border_coeff,← entry,turn,hs.dir_entry (i := 0) (by decide) (by omega),← hm]
    exact h.low
  have hn : border (turn n P) ≠ 0 := fun hz => h₀ (by rw [hz,coeff_zero])
  refine ⟨⟨hn,le_antisymm (natTrailingDegree_le_of_ne_zero h₀) ?_⟩,?_⟩
  · have hu := coeff_natTrailingDegree_ne_zero.mpr hn
    rw [border_coeff] at hu
    obtain ⟨m,hm',ht⟩ := reindex_hit (w := dir (-1) 1) (R := n)
      (i := 1) (P := P) (MvPolynomial.mem_support_iff.mpr hu)
    have hb := hs _ hm'
    rw [wt_dir] at hb
    rw [idx_eq_iff,wt_dir] at ht
    omega
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [border_coeff]
    by_contra hu
    have hv := reindex_y (w := dir (-1) 1) n h.box.right _ (MvPolynomial.mem_support_iff.mpr hu)
    rw [wt_axis,idx_right] at hv
    omega
  rw [border_coeff,← entry,turn,hs.dir_entry (i := 3*e) (by decide) (by omega),
    show 2*n = 6*e by omega]
  exact h.high

theorem source {s : Coords K} (h : Eighteen.Wide P Q s J) :
    localJac 12 18 (turn 6 P) (turn 9 Q) =
      x K^23 * (MvPolynomial.C J*(y K+MvPolynomial.C s.u*x K^2-
        MvPolynomial.C s.L*x K^3+MvPolynomial.C (s.a*s.c)*x K^4+MvPolynomial.C s.a*x K^5)) := by
  have ha : dir (-1) 1 = inward (-1) 1 := by funext i; fin_cases i <;> norm_num
  have hp : Bound (dir (-1) 1) P 6 := h.small.side
  have hq : Bound (dir (-1) 1) Q 9 := h.big.side
  rw [ha] at hp hq
  have hj := reindex_inward hp hq 6 9
  have he : localJac 6 9 P Q =
      MvPolynomial.C J*(x K^10*y K^1)+MvPolynomial.C (J*s.u)*(x K^11*y K^0)-
      MvPolynomial.C (J*s.L)*(x K^12*y K^0)+
      MvPolynomial.C (J*(s.a*s.c))*(x K^13*y K^0)+MvPolynomial.C (J*s.a)*(x K^14*y K^0) := by
    rw [h.source,target_eq]
    simp
    ring
  rw [Int.cast_one,one_mul,one_mul,one_mul,he,map_add,map_add,map_sub,map_add,reindex_xy,reindex_xy,
    reindex_xy,reindex_xy,reindex_xy] at hj
  rw [turn,turn,ha]
  norm_num at hj ⊢
  rw [hj]
  ring

theorem scaled {s : Coords K} (h : Eighteen.Wide P Q s J) {t : K} (ht : t ≠ 0) :
    First (localJac 12 18 (MvPolynomial.C t*turn 6 P) (MvPolynomial.C t*turn 9 Q))
      23 (C (t*t*J)*X) := by
  rw [localJac_scale,source h,mul_left_comm]
  refine ⟨mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht ht) h.jn)) X_ne_zero,
    _,rfl,?_⟩
  simp [mul_assoc]

end J2.Broad
