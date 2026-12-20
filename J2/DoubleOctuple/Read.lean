module

public import J2.DoubleOctuple.Fork
public import J2.Residue.ReadZoom
import J2.Residue.RootSum
import J2.MomentOrder.Group
import J2.Poles.GroupMoments
import J2.Poles.JetGap
import J2.DoubleOctuple.Jet

/-! # Concentration at the eightfold descendant and the first residue at order 48 -/

@[expose] public section
noncomputable section
namespace J2.DoubleOctuple
open Polynomial Residue Poles CommonRow Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

open scoped Classical

namespace Fork

variable (h : Fork P Q H w)
include h

theorem concentrate (hi : i ≤ 13)
    (hv : AtIndex (focus 3 1 22 P) (G*focus 3 1 33 Q) 22 256 i v) :
    Value (center w (focus 3 1 22 P)) (center w (G*focus 3 1 33 Q)) 16 256 i v := by
  obtain ⟨hm,hd,⟨α,ha,hf⟩,_⟩ := h.split.normalized h.tie
  obtain ⟨u,hu,hv⟩ := hv.root_sum hf ha hm hd (by decide) (by decide) (by omega)
  have ht := h.split.col_ne h.tie.bp
  have hw := (GD.unit_order ht w).trans h.heavy
  have hr := (rootMultiplicity_pos hm.ne_zero).mp (show 0 < _ by rw [hw]; decide)
  have he := hv w hr
  rw [hw] at he
  rw [← hu,Finset.sum_eq_single_of_mem w ((GD.root_mem hm.ne_zero).mpr (by rw [hw]; decide))]
  · exact he
  intro x hx hn
  have hp := (GD.root_mem hm.ne_zero).mp hx
  have hl := (GD.unit_order ht x).trans_le (h.light hn)
  have hv' := hv x ((rootMultiplicity_pos hm.ne_zero).mp hp)
  rw [map_mul] at hv'
  exact MomentOrder.light (i := i) (N := 256) (k := 2*(GD.unitLeading (col H)).rootMultiplicity x)
    ((h.chart.focus_source h.tie h.cut).single.centered x)
    (by omega) (l := 6) (by decide) (by omega) (by omega) (by omega)
    hv'

omit [IsAlgClosed K] [CharZero K] in
theorem change (hg : zoom 3 1 G = x K^k*R) :
    zoom 3 1 (G*Q) = x K^(99+k)*(R*focus 3 1 33 Q) := by
  have hq := h.tie.second
  rw [← Nat.cast_mul] at hq
  rw [map_mul,hg,zoom_eq hq,focus,Nat.cast_mul,pow_add]
  ring

theorem read (hg : zoom 3 1 G = x K^k*R) (hk : k ≤ 3) (he : i = j+36+k)
    (hj : j ≤ 13) (hv : Value P (G*Q) 22 512 i v) :
    Value (center w (focus 3 1 22 P)) (center w (R*focus 3 1 33 Q)) 16 256 j v :=
  h.concentrate hj (hv.zoom_to (by decide) h.tie.ap h.tie.bp h.tie.first
    (h.change hg) (by omega) (by omega))

theorem early (hi : i < 48) (hv : Value P (G*Q) 22 512 i v) : v = 0 := by
  by_contra hn
  have hg : zoom 3 1 G = x K^0*zoom 3 1 G := by simp
  have he := hv.zoom_min hn (by decide) h.tie.ap h.tie.bp h.tie.first
    (show x K^(99+0) ∣ zoom 3 1 (G*Q) from ⟨_,h.change hg⟩) (by decide)
  have hu := h.read (j := i-36) hg (by decide) (by omega) (by omega) hv
  exact hn (weight_early h.child (by decide +kernel) (by decide : Nat.Coprime 4 3)
    rfl (by omega) (by decide) hu)

theorem nonzero (hv : Value P Q 22 512 48 0) : False := by
  have hg : zoom 3 1 (1 : Plane K) = x K^0*1 := by simp
  rw [← one_mul Q] at hv
  have hu := h.read (j := 12) hg (by decide) rfl (by decide) hv
  rw [one_mul] at hu
  obtain ⟨U,V,path,h',t⟩ := h.terminal
  exact h'.jet_gap t Jet.test (δ := 1) rfl (by decide) rfl (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (hu.shifts (by decide) path)

end Fork

end J2.DoubleOctuple
