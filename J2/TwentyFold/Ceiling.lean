module

public import J2.TwentyFold.Early
public import J2.Minors.Allocation
public import J2.Minors.Reflect
public import J2.MomentOrder.Lower
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # Order and equality in the reverse determinants of the five physical moments -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open Polynomial Residue Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R : Plane K} {f g : K[X]} {z J a u : K} {i j m n : ℕ} {w : Weight}

variable {T : ℕ → Plane K} {M : ℕ → K[X]}

private def rev (k : Fin (j+1)) := k.rev.val

omit [CharZero K] [IsAlgClosed K] in
private theorem diagonal (h : ∀ l < j, M l = 0) :
    (block M (Fin.val : Fin (j+1) → ℕ) rev).det = M j^(j+1) := by
  rw [Matrix.det_of_isLowerTriangular]
  · have he (k : Fin (j+1)) : k.val+rev k = j := by rw [rev,Fin.val_rev]; omega
    simp [block,he]
  intro r s hrs
  change M (r.val+rev s) = 0
  apply h
  change r.val < s.val at hrs
  rw [rev,Fin.val_rev]
  omega

def Moments (P Q : Plane K) (T : ℕ → Plane K) : Prop :=
  ∀ j, Residue.Table P (y K^j*Q) (T j) 54 (j+81) 2

omit [CharZero K] [IsAlgClosed K] in
theorem Split.rows (h : Split P Q R f z J) : ∃ T, Moments P Q T := by
  choose T ht using MomentOrder.moment_table h.table (by decide) (by decide)
  exact ⟨T,ht⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem reflected_hit (t : Moments P Q T) (h : ∀ l < j, forward T 54 l = 0)
    (hi : (forward T 54 j).natDegree = i) (hn : forward T 54 j ≠ 0)
    (hk : i+n = 56+j*2) :
    (block (reflected T 2 54 81) (Fin.val : Fin (j+1) → ℕ) rev).det.coeff ((j+1)*n) ≠ 0 := by
  have hs : (∑ r : Fin (j+1), r.val)+(∑ r : Fin (j+1), rev r) = (j+1)*j := by
    rw [← Finset.sum_add_distrib]
    have he (k : Fin (j+1)) : k.val+rev k = j := by rw [rev,Fin.val_rev]; omega
    simp [he]
  rw [← mirror t (k := 56) (by decide),hs,diagonal h,coeff_reflect,
    show (j+1)*56+(j+1)*j*2 = (j+1)*i+(j+1)*n by rw [← mul_add,hk]; ring,
    revAt_le (Nat.le_add_left _ _),Nat.add_sub_cancel,← hi,coeff_pow_mul_natDegree]
  exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hn)

def cutoff (j : ℕ) := if j = 2 then 31 else 28+j

theorem Split.ceiling (h : Split P Q R f z J) (t : Moments P Q T) (hj : j ≤ 4)
    (hz : ∀ l < j, forward T 54 l = 0) :
    (forward T 54 j).natDegree < cutoff j := by
  let i := (forward T 54 j).natDegree
  have hi : i ≤ 56+j*2 := (reflect_entry (t j) (by omega : 56+j*2+(54-1)*2 = (j+81)*2)).1
  by_contra! hu
  change cutoff j ≤ i at hu
  unfold cutoff at hu
  have hn : forward T 54 j ≠ 0 := by
    intro he
    have : i = 0 := by simp [i,he]
    split at hu <;> omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
  have he := reflected_hit t hz (i := i) rfl hn hk.symm
  have ht := reverse_table (N := 10000) (d := 4) h.table t
  have hs : Source (invert 2 54 P) (invert 2 81 Q) 54 81 (-1) :=
    h.table.source h.source (by decide) (by decide) (by decide)
  have hr := MomentOrder.ratio_of_source hs
  have hr' (r : Fin (j+1)) : r.val ≤ 4 := by omega
  have hs' (r : Fin (j+1)) : rev r ≤ 4 := hr' _
  have hl : (j+1)*k+(j+1+2*4+1)*54 < 10000 := by
    have := Nat.mul_le_mul (show j+1 ≤ 5 by omega) (show k ≤ 64 by omega)
    omega
  have ho := ht.order (by decide) hr (by decide) hl hr' hs' he
  have heq : ((↑(j+1:ℕ):ℤ)*54+↑((j+1)*k:ℕ)-↑(j+1:ℕ)*81)*54 ≤
      (↑(j+1:ℕ):ℤ)*↑(j+1:ℕ)*54 := by
    interval_cases j <;> norm_num at hk hu ⊢ <;> omega
  obtain ⟨hb,hw⟩ := Residue.tilt h.table.first h.levelP (u := 1) (by decide)
  obtain ⟨a,ha,ha'⟩ := h.mass
  have hd := ht.allocation_at (by decide) h.back hr (by decide) hl hr' hs' he heq
    (by decide) (by decide) (by decide) hb a
  rw [faceCol,← hb.border_reindex,hw] at hd
  have hp : Bound (dir 2 3) P 162 := h.levelP
  change 54 ∣ (j+1)*(border (reindex (dir 2 3) 162 1 P)).rootMultiplicity a at hd
  rw [hp.border_reindex] at hd
  change 54 ∣ (j+1)*(faceCol (dir 2 3) 162 P).rootMultiplicity a at hd
  have h₀ := h.orders.2
  have hm := h₀.orders (by decide) (by decide) (by decide)
    (top_of_mem hp h₀.vertex (by simp [wt_idx])) a
  unfold Order at ho
  interval_cases j <;> norm_num at hk hu ho hd <;> omega

end J2.TwentyFold
