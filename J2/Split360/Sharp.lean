module

public import J2.Split360.Minor
public import J2.RationalMinors.Shear
public import J2.RationalMinors.Crossing
public import J2.Minors.Allocation

/-! # Equality in the estimate at infinity -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open RationalMinors Minors

namespace Board
variable (h : Board P Q T b e u v J)
include h

theorem budget (hr : Rows Q (P^2) 60 1 A M) (hd : A*slice Q 60 ≠ 0) :
    (principal M 2).det ≠ 0 ∧
    2*(A*slice Q 60).natDegree ≤ (principal M 2).det.natDegree+20 := by
  have hs := h.horizontal
  have hy := (hs.minimal.horizontal_right hs.right).bound
  have hpow : Powered Q (P^2) := ⟨Q,P,1,2,hs.minimal.keller.swap,by decide,(pow_one _).symm,rfl⟩
  have h₀ : M 0 = 0 := by
    by_contra hn
    have hn' : (principal M 1).det ≠ 0 := by rw [first];exact hn
    have hi := hr.infinity_powered hpow hy (by decide) hd (by decide) hn'
      h.rightOrders.2.1 (by decide) (total_bound hs.data.right) (by decide)
    rw [first] at hi
    have hb : (A*slice Q 60).natDegree ≤ (M 0).natDegree+2*2 := by
      refine atPair (b := b) hd hn (fun t ht => ?_) (fun t ht ht' => ?_)
      · have := (h.atHeavy ht hr hd (by decide : 0 ≤ 2)).2 hn
        omega
      have hl := h.light ht ht'
      have hf := hr.finite_powered (z := t) hpow hy hd (by decide) hn' (by omega)
      rw [first] at hf
      omega
    omega
  have hn := (h.atHeavy (t := 0) (.inl rfl) hr hd (by decide : 1 ≤ 2)).1 rfl
  have hh : (principal M 2).det ≠ 0 := by rw [Split360.second M h₀]; exact neg_ne_zero.mpr (pow_ne_zero _ hn)
  refine ⟨hh,?_⟩
  have hb : (A*slice Q 60).natDegree ≤ (M 1).natDegree+2*5 := by
    refine atPair (b := b) hd hn (fun t ht => ?_) (fun t ht ht' => ?_)
    · have := (h.atHeavy ht hr hd (by decide : 1 ≤ 2)).2 hn
      omega
    have hl := h.light ht ht'
    have hf := hr.finite_powered (z := t) hpow hy hd (by decide) hh (by omega)
    rw [Split360.second M h₀,show -(M 1)^2 = (M 1)^2*C (-1) by simp,
      scaled_order (pow_ne_zero _ hn) (by simp),order_pow hn] at hf
    omega
  rw [Split360.second M h₀,natDegree_neg,natDegree_pow]
  omega

theorem sharp :
    ∃ B M i, Minors.Table (atInfinity 360 Q) (atInfinity 270 P^2) B 60 2400 1 M ∧
      (∃ a : K, a ≠ 0 ∧ border (atInfinity 360 Q) = C a*border B) ∧
      (principal M 2).det.coeff i ≠ 0 ∧ i ≤ 384 := by
  have hs := h.horizontal
  have hy := (hs.minimal.horizontal_right hs.right).bound
  have hh : Bound (dir 1 1) P ↑(270:ℕ) := total_bound hs.data.left
  have hg : Bound (dir 1 1) Q ↑(360:ℕ) := total_bound hs.data.right
  obtain ⟨hd,hk,_⟩ := h.rightOrders
  have ht : (slice (reindex (dir 1 1) ↑(360:ℕ) 1 Q) 60).eval 0 ≠ 0 :=
    hg.dir_top (i := (slice Q 60).natDegree) (by decide) (by rw [hk];decide)
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hd)
  obtain ⟨A,M,hA,t⟩ := rows (Q := P^2) hy (by decide) hd 1
  obtain ⟨hn,he⟩ := h.budget t (mul_ne_zero hA hd)
  obtain ⟨B,L,i,ht',hb,hi,hu⟩ := t.reverse hy (by decide) hg (hh.pow 2) ht
    (mul_ne_zero hA hd) (by decide) hn he 2400
  rw [hh.reindex_pow] at ht'
  exact ⟨B,L,i,ht',⟨_,ht,hb⟩,hi,by omega⟩

end Board

end J2.Split360
