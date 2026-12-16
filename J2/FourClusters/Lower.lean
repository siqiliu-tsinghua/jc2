module

public import J2.FourClusters.Orbit
public import J2.IntegralAxis.Lower
public import J2.OneNinetyTwo.Cancel

/-! # The sharp second trace removes all exterior slopes above one -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b l : K}
    {f g L : K[X]} {D c m n i j k N : ℕ}


structure Stage (P Q : Plane K) (f : K[X]) (J : K) : Prop extends Input P Q f J where
  leftGrid : Grid P 2 3 48
  rightGrid : Grid Q 2 3 64

namespace Stage

omit [IsAlgClosed K] in
theorem shift (h : Stage P Q f J) (hi : 0 < i) (ha : PureRow (dir 1 i) Q 64 z) :
    Stage (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q) f J := by
  by_cases hz : z = 0
  · simpa [hz,shiftY] using h
  have hh := IntegralAxis.aligned (p := 3) (m := 64) h.rightGrid ha hz (by decide) (by decide)
  exact ⟨h.toInput.shift hi z,h.leftGrid.shift hh z,h.rightGrid.shift hh z⟩

omit [CharZero K] [IsAlgClosed K] in
theorem vertex (h : Stage P Q f J) : idx 0 64 ∈ Q.support := by
  apply MvPolynomial.mem_support_iff.mpr
  have hd : (f^4).natDegree = 64 := by rw [natDegree_pow,h.degree]
  rw [← border_coeff,h.second,← hd,coeff_natDegree,(h.monic.pow 4).leadingCoeff]
  exact one_ne_zero

theorem together (h : Stage P Q f J) (hq : Level (dir 1 1) Q 64) :
    Level (dir 1 1) P 48 := by
  have hh : Tall Q 64 10 (f^4) := by
    refine ⟨by decide,by decide,layer_border h.second (pow_ne_zero _ h.monic.ne_zero) _,
      not_full_of_order (pow_ne_zero _ h.monic.ne_zero) (z := 0) ?_ ?_,?_⟩
    · rw [order_pow h.monic.ne_zero,h.zero]; decide
    · rw [order_pow h.monic.ne_zero,h.zero,natDegree_pow,h.degree]; decide
    rw [natDegree_pow,h.degree]; decide
  have hj : localJac 64 48 Q P = MvPolynomial.C (-J)*x K^102 := by
    rw [map_neg,neg_mul,← show localJac 48 64 P Q = _ from h.equation]
    unfold localJac; ring
  have hg : Guides Q (↑(64*1:ℕ)) P (↑(48*1:ℕ)) (↑(48*1:ℕ)) :=
    (hh.outer (layer_border h.first (pow_ne_zero _ h.monic.ne_zero) _)
      (neg_ne_zero.mpr h.jn) (by decide) hj).1
  exact hg.bound_at (by decide) (by decide) h.vertex
    (fun he => pow_ne_zero 3 h.monic.ne_zero (by rw [← h.first,he,map_zero])) hq

theorem lower_aux (h : Stage P Q f J)
    (ht : Table Q P T 64 48 16) (hh : Table Q (P^3) H 64 144 16)
    (hr : entry H 81 63 ≠ 0) (hk : 1 ≤ k) (hk' : k ≤ 16) (hq : Level (dir 1 k) Q 64) :
    ∃ U V, Stage U V f J ∧ Level (dir 1 1) U 48 ∧ Level (dir 1 1) V 64 := by
  induction k,hk using Nat.le_induction generalizing P Q T H with
  | base => exact ⟨_,_,h,h.together hq,hq⟩
  | succ k hk ih =>
    have hj := (ht.source h.toFace.source.swap (E' := 960) (F' := 720)
      (by decide) rfl rfl).power 3
    rw [← ht.invert_power] at hj
    let u := 16-(k+1)
    obtain ⟨z,t,_,hle,he,hb,hs⟩ := hh.power_witness (i := 81) (d := 1215) (by decide)
      hj (by decide) hr (by decide) (by decide : 0 < 1) hq
      (show u+(k+1) = 1*16 by omega) (by unfold u; omega)
    simp only [one_mul,Nat.cast_one] at he hb hs
    have ha : (↑(960-u*64:ℕ):ℤ)+↑(1215+u*(64-1):ℕ)-↑(720*3:ℕ) = k := by
      unfold u; omega
    rw [ha] at hb hs
    obtain rfl : t = 64 := by
      have hp : (k:ℤ)*64 ≤ k*(t:ℤ) := by omega
      exact hle.antisymm (Int.ofNat_le.mp (le_of_mul_le_mul_left hp (by omega : (0:ℤ) < k)))
    have hz := hq.after_step (hs (by omega))
    have hp : PureRow (dir 1 (↑(k+1:ℕ))) Q 64 z := by
      have ht' := top_of_mem hq h.vertex (by simp [wt_idx])
      exact full_multiplicity (ht'.faceCol_ne (by simp))
        (hq.faceCol_degree h.vertex (by simp) (by simp)) he
    have hw := hh.shear hk' z
    rw [map_pow] at hw
    exact ih (h.shift (by omega) hp) (ht.shear hk' z) hw
      ((Low.shear_entry hh.low (by decide) _ _ _).trans_ne hr) (by omega) hz

theorem lower (h : Stage P Q f J) (r : Wheel f a b l)
    (hp : Level (dir 1 16) P 48) (hq : Level (dir 1 16) Q 64) :
    ∃ U V, Stage U V f J ∧ Level (dir 1 1) U 48 ∧ Level (dir 1 1) V 64 := by
  have hm := OneNinetyTwo.monic_of_border (γ := 16) (m := 48) hp (by decide)
    (by rw [h.first]; exact h.monic.pow _) (by rw [h.first,natDegree_pow,h.degree])
  have hn := OneNinetyTwo.monic_of_border (γ := 16) (m := 64) hq (by decide)
    (by rw [h.second]; exact h.monic.pow _) (by rw [h.second,natDegree_pow,h.degree])
  obtain ⟨R,hR⟩ := table hm (by decide) (by decide : 0 < 16) hp (n := 64) hq
  obtain ⟨T,ht⟩ := table hn (by decide) (by decide : 0 < 16) hq (n := 48) hp
  obtain ⟨H,hh⟩ := table hn (by decide) (by decide : 0 < 16) hq
    (n := 144) ((hp.pow 3).mono (by decide))
  have hv : AtIndex P Q 48 400 20 0 := by
    simpa only [pow_one] using hR.power_vanish (p := 1) (i := 20) (j := 252)
      (G := 720) (H := 960) (by decide) (by decide) h.toFace.source (by decide) rfl rfl
      (by decide) (by decide) (by decide) 400
  exact h.lower_aux ht hh (fun he => nonzero h.toInput r h.leftGrid h.rightGrid hv
    ⟨_,_,hh.forward 400,he⟩) (by decide) le_rfl hq

end Stage

end J2.FourClusters
