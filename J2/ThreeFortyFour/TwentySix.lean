module

public import J2.ThreeFortyFour.Fourteen
public import J2.ThreeFortyFour.Third
public import J2.Path.Apply
public import J2.Path.SingleOrbit
public import J2.Cover.Full

/-! # The twenty-sixfold center has the same first two signals as the seventeenfold center -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyFour
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H S : Plane K} {F : K[X]} {z J : K} {m i j : ℕ}

structure Centered (m : ℕ) (P Q R : Plane K) (F : K[X]) (J : K) : Prop extends
    Data 2 3 6 2 30 4 P Q R F J where
  root : F.rootMultiplicity 0 = m
  light : ∀ t, t ≠ 0 → F.rootMultiplicity t ≤ 2

theorem centered (b : Routed P Q H z 2 3 84 30 84 30 3 1 6 2 m ⟨84,3,[]⟩)
    (hm : m = 24 ∨ m = 26) :
    ∃ U V W : Plane K, ∃ G a, Centered m U V W G a := by
  obtain ⟨hz,hl⟩ := b.toBranch.single_orbit (l := 3) (by decide)
    (by rcases hm with rfl|rfl <;> decide +kernel)
  obtain ⟨U,V,W,a,h,_,_⟩ := Cover.full b.toBranch (γ := 4) rfl rfl
  have ho (t : K) : ((GD.unitLeading (col H)).comp (X+C (z^3))).rootMultiplicity t =
      (GD.unitLeading (col H)).rootMultiplicity (t+z^3) := by
    rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C]
  refine ⟨_,_,_,_,_,h.translate (z^3),by rw [ho,zero_add,hz],?_⟩
  intro t ht
  rw [ho]
  obtain ⟨D,hD⟩ := h.clock
  have := hD.no_resonance (t+z^3)
  have := hl (t+z^3) (by simpa using ht)
  omega

theorem Centered.pick (h : Centered m P Q R F J) (hm : m = 24 ∨ m = 26)
    (hr : Piece P (y K^j*Q) P S 60 100) (hi : i ≤ 8) :
    Value P (y K^j*Q) (2*m) 100 i (entry S i 59) := by
  have hz : (border P).rootMultiplicity 0 = 2*m := by
    rw [h.first,order_pow h.monic.ne_zero,h.root]
  have hh := hr.select_power hz (by omega) (by omega) (i := i)
    (by omega : i+2*(2*6) < 100) (h.toData.source.multiple _) (by
      intro t ht _
      rw [h.first,order_pow h.monic.ne_zero]
      have := h.light t ht
      have hu : (↑(2*6:ℕ)+i-↑(3*6:ℕ):ℤ) ≤ 2 := by omega
      exact ⟨by omega,lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg _))
        (by omega)⟩)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hh

theorem twentySix (b : Routed P Q H z 2 3 84 30 84 30 3 1 6 2 26 ⟨84,3,[]⟩) : False := by
  obtain ⟨U,V,W,G,a,h⟩ := centered b (Or.inr rfl)
  have hc := h.toData.at_zero h.root (by decide)
  have ht : Residue.Table U V W 60 90 4 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  have hw (i j : ℕ) (hj : j ≤ 4) (hi : 3*i ≤ 18+j) :
      (forward T 60 j).coeff i = 0 ↔ 3*i < 18+j := by
    rw [forward,slice_coeff]
    exact Fourteen.leading hc (h.pick (Or.inr rfl) ((hT j).forward 100) (by omega)) hj hi
  exact third_bound h.toData hT (fun i j hj hi => (hw i j hj hi.le).mpr hi)
    (mt (hw 6 0 (by decide) le_rfl).mp (by decide)) (mt (hw 7 3 (by decide) le_rfl).mp (by decide))

end J2.ThreeFortyFour
