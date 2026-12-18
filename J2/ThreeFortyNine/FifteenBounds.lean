module

public import J2.ThreeFortyNine.Recurrence
public import J2.MomentOrder.FirstLight

/-! # The light pole and reverse bounds for the fifteenfold root in degree 345 -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyNine.Fifteen
open Polynomial Residue Poles Minors MomentOrder Fifteen37

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {F : K[X]} {z J : K} {T : ℕ → Plane K} {μ : ℕ → K}

open scoped Classical

structure Input (P Q R : Plane K) (F : K[X]) (z J : K) : Prop extends
    Data 2 3 23 4 23 6 P Q R F J where
  ne : z ≠ 0
  root : F.rootMultiplicity 0 = 15
  other : 0 < F.rootMultiplicity z ∧ F.rootMultiplicity z ≤ 5
  light : ∀ t : K, t ≠ 0 → t ≠ z → F.rootMultiplicity t ≤ 3

namespace Input
variable (h : Input P Q R F z J)
include h

theorem ceiling (hT : ∀ j, Residue.Table P (y K^j*Q) (T j) 46 (j+69) 6) :
    Ceiling (forward T 46) := by
  have ht : Residue.Table P Q R 46 69 6 := h.table
  have hs : Source (invert 6 46 P) (invert 6 69 Q) 230 345 2 :=
    ht.source h.toData.source (by decide) (by decide) (by decide)
  have hh := ratio_of_source hs
  have hw : principalDet (forward T 46) 1 = forward T 46 0 := by
    simp [principalDet,block]
  constructor
  · rw [← hw]
    exact principal_degree ht hT (by decide) (k := 144) rfl hh (by decide)
      (N := 144) (by simp) (by decide)
  · exact principal_degree ht hT (by decide) (k := 144) rfl hh (by decide)
      (N := 300) (by simp [Fin.sum_univ_succ]) (by decide)
  · exact principal_degree ht hT (by decide) (k := 144) rfl hh (by decide)
      (N := 468) (by simp [Fin.sum_univ_succ]) (by decide)
  · exact principal_degree ht hT (by decide) (k := 144) rfl hh (by decide)
      (N := 648) (by simp [Fin.sum_univ_succ]) (by decide)
  exact principal_degree ht hT (by decide) (k := 144) rfl hh (by decide)
    (N := 840) (by simp [Fin.sum_univ_succ]) (by decide)

theorem impossible (hn : minorAt μ 0 ≠ 0)
    (hw : ∀ {j i : ℕ} {v : K}, j ≤ 5 → 2*i ≤ 3*(16+j) →
      Value P (y K^j*Q) 30 128 i v → v = if 2*i = 3*(16+j) then μ (j/2) else 0) :
    False := by
  have ht : Residue.Table P Q R 46 69 6 := h.table
  choose T hT using moment_table ht (by decide) (by decide)
  have hp (i j : ℕ) : Probe P (y K^j*Q) (border P) 46 128 i ((forward T 46 j).coeff i) :=
    ⟨_,_,(hT j).forward _,rfl,(slice_coeff ..).symm⟩
  choose! a ha using fun i (hi : i ≤ 30) =>
    readings (d := 5) (fun j _ => hp i j) (by decide) (by omega)
  have ho (x : K) : (border P).rootMultiplicity x = 2*F.rootMultiplicity x := by
    rw [h.first,order_pow h.monic.ne_zero]
  have hs : Source P Q 46 69 4 := h.toData.source
  have h₀ : 0 ∈ (border P).roots.toFinset :=
    (GD.root_mem ht.monic.border_monic.ne_zero).mpr (by rw [ho,h.root]; decide)
  obtain ⟨hl,hl'⟩ := h.other
  have hz : z ∈ (border P).roots.toFinset :=
    (GD.root_mem ht.monic.border_monic.ne_zero).mpr (by rw [ho]; omega)
  apply (h.ceiling hT).exclude (L := fun i => a i z 0) (z := z) _ hn
  refine ⟨h.ne,?_,?_⟩
  · intro i hi
    exact MomentOrder.light (hs.centered z).single (l := 10) (by omega)
      (by decide) (by omega) (by rw [ho]; omega) (by rw [ho]; omega)
      (ha i (by omega) z hz 0 (by decide))
  intro i hi he j hj hh
  have hv := ha i hi 0 h₀ j hj
  rw [ho,h.root] at hv
  have hr := hw hj hh (v := a i 0 j) (by simpa [center] using hv)
  rw [← hr]
  refine (ha i hi).two (by decide) (by omega) (hp i j) hj h₀ hz h.ne ?_ ?_
  · intro p hq hq'
    refine first_light (ratio_of_source hs) ha hz (ho z) (by omega) (by omega)
      (by omega) hi ?_ he hq hq'
    have hle : (46 : ℤ)+i-69 ≤ 7 := by omega
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg _)) (by omega)
  intro t ht' ht₀ ht₁ p hq
  have hm := (GD.root_mem ht.monic.border_monic.ne_zero).mp ht'
  have := h.light t ht₀ ht₁
  exact MomentOrder.light (hs.centered t).single (l := 6) (by omega)
    (by decide) (by omega) hm (by rw [ho]; omega) (ha i hi t ht' p hq)

end Input
end J2.ThreeFortyNine.Fifteen
