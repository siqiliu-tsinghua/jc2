module

public import J2.TwinFifteen.Fork
public import J2.Residue.ReadZoom
public import J2.Residue.Multiplier
import J2.Residue.RootSum
import J2.MomentOrder.Group
import J2.Poles.WeightedJet
import J2.DoubleOctuple.Jet
import J2.TwinFifteen.Jet

/-! # Local moments with zero or three extra factors at an octuple centre -/

@[expose] public section
noncomputable section
namespace J2.TwinFifteen
open Polynomial Residue Poles CommonRow Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

open scoped Classical

namespace Fork

variable (h : Fork P Q H w)
include h

theorem concentrate (hi : i ≤ 5)
    (hv : AtIndex (focus 1 1 30 P) (G*focus 1 1 45 Q) 30 256 i v) :
    Value (center w (focus 1 1 30 P)) (center w (G*focus 1 1 45 Q)) 16 256 i v := by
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
  have hl := (GD.unit_order ht x).trans_le (h.small hn)
  have hv' := hv x ((rootMultiplicity_pos hm.ne_zero).mp hp)
  rw [map_mul] at hv'
  exact MomentOrder.light (i := i) (N := 256) (k := 2*(GD.unitLeading (col H)).rootMultiplicity x)
    ((h.chart.focus_source h.tie h.cut).single.centered x)
    (by omega) (l := 2) (by decide) (by omega) (by omega) (by omega)
    hv'

omit [IsAlgClosed K] [CharZero K] in
theorem change (hg : zoom 1 1 G = x K^k*R) :
    zoom 1 1 (G*Q) = x K^(45+k)*(R*focus 1 1 45 Q) := by
  have hq := h.tie.second
  rw [← Nat.cast_mul] at hq
  rw [map_mul,hg,zoom_eq hq,focus,Nat.cast_mul,pow_add]
  ring

theorem read (hg : zoom 1 1 G = x K^k*R) (hk : k ≤ 6) (he : i = j+16+k)
    (hj : j ≤ 5) (hv : Value P (G*Q) 30 512 i v) :
    Value (center w (focus 1 1 30 P)) (center w (R*focus 1 1 45 Q)) 16 256 j v :=
  h.concentrate hj (hv.zoom_to (by decide) h.tie.ap h.tie.bp h.tie.first
    (h.change hg) (by omega) (by omega))

omit h [CharZero K] [IsAlgClosed K] in
theorem stationary (P Q : Plane K) : Carry P Q P Q 0 0 := by
  intro G m N i v _ hv
  simpa using hv

theorem early (hg : zoom 1 1 G = x K^k*R) (hk : k ≤ 6)
    (ht : x K^k ∣ test 1 3 w 0 0 R) (hi : 3*i < 57+4*k)
    (hv : Value P (G*Q) 30 512 i v) : v = 0 := by
  by_contra hn
  have he := hv.zoom_min hn (by decide) h.tie.ap h.tie.bp h.tie.first
    (show x K^(45+k) ∣ zoom 1 1 (G*Q) from ⟨_,h.change hg⟩) (by omega)
  have hu := h.read (j := i-16-k) hg hk (by omega) (by omega) hv
  have t := h.terminal
  exact hn (Carry.early (stationary _ _) hu (by decide) t.ap t.bp t.first t.second
    (d := k) (by simpa using ht) (by omega) (by omega))

theorem nonzero (hg : zoom 1 1 G = x K^k*R)
    (ht : test 1 3 w 0 0 R = x K^k*T) (hb : border T = C b*X^k) (hb' : b ≠ 0)
    (hk : k ≤ 4) (hi : 3*i = 57+4*k)
    (hv : Value P (G*Q) 30 512 i 0) : False := by
  have hu := h.read (j := i-16-k) hg (by omega) (by omega) (by omega) hv
  have t := h.terminal
  have hd := h.child.first.column_degree t.ap t.bp t.first
  obtain ⟨D,hD,hc,hdiv⟩ := Carry.leading (stationary _ _) hu (by decide) t.ap t.bp t.first
    t.second (d := k) (W := T) (by simpa using ht) (by omega) (by omega) hd
  rw [hb] at hdiv
  rw [zero_mul] at hc
  rcases (show k = 0 ∨ k = 3 by omega) with rfl | rfl
  · exact h.child.weighted_jet_gap t DoubleOctuple.Jet.test (δ := 1) rfl (by decide) rfl
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
      rfl (w := 0) rfl (by decide) (by decide) (by decide) (by decide) hb' hD hc hdiv
  exact h.child.weighted_jet_gap t Jet.test (δ := 1) rfl (by decide) rfl
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
    rfl (w := 3) rfl (by decide) (by decide) (by decide) (by decide) hb' hD hc hdiv

end Fork

end J2.TwinFifteen
