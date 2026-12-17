module

public import J2.NestedSevens.Exterior

/-! # Removing all exterior slopes down to the undivided reverse chart -/

@[expose] public section
noncomputable section
namespace J2.NestedSevens
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W : Plane K} {f g : K[X]} {J z w v : K}
   {k : ℕ} {r : Weight}

namespace Ready

variable (h : Ready P Q f J z v)
include h

theorem unit (hp : Level (dir 1 1) P 28) : MonicY P 28 := by
  refine ⟨hp.axis_of_level (by decide),?_⟩
  change Bound (dir 1 1) P (↑(28:ℕ)*1) at hp
  have he : (f^2).natDegree = 28 := by rw [natDegree_pow,h.degree]
  rw [hp.slice_corner,h.first,← he,coeff_natDegree,(h.monic.pow 2).leadingCoeff,map_one]

variable [CharZero K] [IsAlgClosed K]

theorem pure (hx : 0 < r 0) (ha : r 0 < r 1)
    (hp : Level r P 28) : ∃ a : K, PureRow r P 28 a := by
  have hy := hx.trans ha
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hn := ht.faceCol_ne hx.ne'
  have hd := hp.faceCol_degree h.vertex hx hy
  obtain ⟨a,ha'⟩ := IsAlgClosed.exists_root _ (by
    rw [degree_eq_natDegree hn,hd]; simp)
  have hb := h.outer.2 hy hx.ne' (by omega) ht a
  have hk := Nat.le_of_dvd ((rootMultiplicity_pos hn).mpr ha') hb
  exact ⟨a,full_multiplicity hn hd (le_antisymm ((order_le_degree _ _).trans_eq hd) hk)⟩

theorem lower (hk : 1 ≤ k) (hp : Level (dir 1 k) P 28) :
    ∃ U V, Ready U V f J z v ∧ Level (dir 1 1) U 28 ∧ Level (dir 1 1) V 42 := by
  induction k,hk using Nat.le_induction generalizing P Q with
  | base =>
    exact ⟨P,Q,h,hp,h.outer.1.bound_at (m := 28) (n := 42) (l := 1) (by decide) (by decide)
      h.vertex (fun hz => pow_ne_zero 3 h.monic.ne_zero (by rw [← h.second,hz,map_zero])) hp⟩
  | succ k hk ih =>
    obtain ⟨b,hb⟩ := h.pure (by simp) (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨ht,hm⟩ := hb.translate hp (by simp) (n := k+1) (by simp)
    have hh := h.shear (by omega : 0 < k+1) b
    refine ih hh (advance ht hm (by decide) (by simp) rfl (by simp) ?_)
    intro u t h₁ h₂ h₃
    apply hh.pure _ _ h₃
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
    have hk' : (1:ℤ) ≤ k := by omega
    nlinarith

end Ready

end J2.NestedSevens
