module

public import J2.NinetyNine.EightSupport
public import J2.Residue.Sharp

/-!
# Equality in the reversed pole estimate

For exterior degrees `ml,nl`, a nonzero residue at index `(n-m+1)l`
forces a common polynomial shift down to level `l`.  The shift can be
tracked on the original pair, including the case of a nonconstant center.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {l k m n γ i d : ℕ} {z : K} {c : ℤ}

theorem Level.after_step (h : Level (dir 1 (↑(k+1:ℕ))) P m)
    (he : Bound (inward 1 1) (center z (reindex (dir 1 (↑(k+1:ℕ))) (m*↑(k+1:ℕ)) 1 P))
      (-(m:ℤ))) : Level (dir 1 k) (subst (x K) (shiftY (k+1) z) P) m := by
  rw [← reindex_shear (l := k+1) (by simp)] at he
  have hb := h.subst (bound_x _ _) (bound_shiftY (n := k+1) (w := dir 1 (↑(k+1:ℕ))) (by simp) z)
  intro d hd
  have hh := hb _ hd
  rw [wt_dir,dir_one] at hh
  let u := (m*↑(k+1:ℕ)-((d 0:ℤ)+d 1*↑(k+1:ℕ))).toNat
  have hu : (d 0:ℤ)+u+d 1*↑(k+1:ℕ) = m*↑(k+1:ℕ) := by unfold u; omega
  have hm := hb.reindex_entry hu
  unfold entry at hm
  rw [idx_eta] at hm
  have ht := he _ (mem_support_iff.mpr (hm.trans_ne (mem_support_iff.mp hd)))
  rw [wt_inward,idx_left,idx_right] at ht
  rw [wt_dir,dir_one]
  push_cast at hu
  linear_combination ht + hu

namespace Residue

theorem Table.shear (h : Table P Q R m n γ) (hk : k ≤ γ) (z : K) :
    Table (subst (x K) (shiftY k z) P) (subst (x K) (shiftY k z) Q)
      (subst (x K) (shiftY k z) R) m n γ := by
  have hb : Bound (dir 1 (↑γ)) (shiftY k z) (↑γ) :=
    bound_shiftY (by rw [dir_zero,dir_one]; omega) z
  have he : shiftY k z = moveY (-(Polynomial.C z*Polynomial.X^k)) := by simp [shiftY,moveY]
  have hv := bound_shiftY (n := k) (w := axis 1) (by simp [axis]) z
  obtain ⟨L,hl,heq⟩ := h.div
  refine ⟨⟨h.monic.bound.subst (bound_x _ _) hv,?_⟩,h.first.subst (bound_x _ _) hb,
    h.second.subst (bound_x _ _) hb,h.low.subst (bound_x _ _) hv,
    h.numerator.subst (bound_x _ _) hb,_,hl.subst (bound_x _ _) hb,?_⟩
  · rw [he,h.monic.bound.slice_moveY,h.monic.top]
  · rw [heq,map_add,map_mul]

theorem Low.shear_entry (h : Low R m) (hm : 0 < m) (k i : ℕ) (z : K) :
    entry (subst (x K) (shiftY k z) R) i (m-1) = entry R i (m-1) := by
  have hb : Bound (axis 1) R (↑(m-1:ℕ)) := by rw [Nat.cast_sub hm]; exact h
  rw [← slice_coeff,← slice_coeff,
    show shiftY k z = moveY (-(Polynomial.C z*Polynomial.X^k)) by simp [shiftY,moveY],
    hb.slice_moveY]

theorem Source.shear {E F : ℕ} (h : Source P Q E F c) (k : ℕ) (z : K) :
    Source (subst (x K) (shiftY k z) P) (subst (x K) (shiftY k z) Q) E F c := by
  obtain ⟨J,hJ⟩ := h
  refine ⟨J,?_⟩
  rw [localJac_subst_y,hJ]; simp [shiftY,x,y]

variable [CharZero K] [IsAlgClosed K] {E F G H : ℕ}

theorem Table.power_step (h : Table P Q R m n γ) (hm : 0 < m)
    (hj : PowerSource (invert γ m P) (invert γ n Q) G H c) (hc : c*m ≤ G)
    (hr : entry R i (m-1) ≠ 0) (hd : i+d+(m-1)*γ = n*γ)
    (he : ((G:ℤ)+d-H)*m = G) (hk : k+1 ≤ γ) (ht : (γ-(k+1))*m < G)
    (hp : Level (dir 1 (↑(k+1:ℕ))) P m) :
    ∃ z : K, Level (dir 1 k) (subst (x K) (shiftY (k+1) z) P) m := by
  let u := γ-(k+1)
  obtain ⟨z,t,_,hle,_,hb,hs⟩ := h.power_witness hm hj hc hr hd (by decide : 0 < 1) hp
    (show u+(k+1) = 1*γ by omega) (by simpa using ht)
  simp only [one_mul] at hb hs
  let a : ℤ := ↑(G-u*m:ℕ)+↑(d+u*(m-1):ℕ)-↑H
  have ha : a*m = ↑(G-u*m:ℕ) := by
    dsimp only [a]
    simp only [Nat.cast_sub (show u*m ≤ G from ht.le),Nat.cast_add,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one]
    linear_combination he
  have hh : 0 < (↑(G-u*m:ℕ):ℤ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht)
  have ha' : 0 < a := pos_of_mul_pos_left (ha.symm ▸ hh) (Nat.cast_nonneg m)
  have ht' : t = m := hle.antisymm
    (Int.ofNat_le.mp (le_of_mul_le_mul_left (ha.le.trans hb) ha'))
  rw [ht'] at hs
  exact ⟨z,hp.after_step (hs ha)⟩

theorem Table.equality_step (h : Table P Q R m n γ) (hm : 0 < m)
    (hj : Source (invert γ m P) (invert γ n Q) G H c) (hc : c*m ≤ G)
    (hr : entry R i (m-1) ≠ 0) (hd : i+d+(m-1)*γ = n*γ)
    (he : ((G:ℤ)+d-H)*m = G) (hk : k+1 ≤ γ) (ht : (γ-(k+1))*m < G)
    (hp : Level (dir 1 (↑(k+1:ℕ))) P m) :
    ∃ z : K, Level (dir 1 k) (subst (x K) (shiftY (k+1) z) P) m :=
  h.power_step hm hj.single hc hr hd he hk ht hp

/-- Descend across all integral slopes in the equality case, carrying
any additional data stable under the intervening shears. -/
theorem Table.equality_lower (h : Table P Q R m n γ) (hm : 0 < m)
    (hj : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (hE : E+G = m*γ) (hF : F+H = n*γ) (hg : (γ-c)*m ≤ G)
    (hr : entry R i (m-1) ≠ 0) (hd : i+d+(m-1)*γ = n*γ)
    (he : ((G:ℤ)+d-H)*m = G) (hl : E = m*l)
    (A : Plane K → Plane K → Prop) (base : A P Q)
    (step : ∀ {U V : Plane K} {a : ℕ} (z : K), l < a → a ≤ γ → A U V →
      A (subst (x K) (shiftY a z) U) (subst (x K) (shiftY a z) V))
    (hk : l ≤ k) (hk' : k ≤ γ) (hp : Level (dir 1 k) P m) :
    ∃ U V, A U V ∧ Level (dir 1 l) U m := by
  induction k,hk using Nat.le_induction generalizing P Q R with
  | base => exact ⟨P,Q,base,hp⟩
  | succ k hk ih =>
    have ht : (γ-(k+1))*m < G := by
      rw [Nat.sub_mul,mul_comm γ,mul_comm (k+1)]
      have hle := Nat.mul_le_mul_left m hk'
      have := Nat.mul_lt_mul_of_pos_left (show l < k+1 by omega) hm
      omega
    obtain ⟨z,hz⟩ := h.equality_step hm (h.source hj hc hE hF) hg hr hd he hk' ht hp
    exact ih (h.shear hk' z) (hj.shear (k+1) z)
      ((Low.shear_entry h.low hm _ _ _).trans_ne hr) (step z (by omega) hk' base) (by omega) hz

end Residue
end J2
