module

public import J2.HorizontalStep.Negative
public import J2.PairColumns.Only
public import J2.RamifiedNine.Angle
public import J2.Path.UniqueCenter

/-! # Both horizontal distributions with a conjugate pair of ninefold roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeHundred
open Polynomial Poles Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem twentySeventh (g : Routed P Q H z 2 3 75 25 60 25 5 2 5 3 9 ⟨60,5,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨T,w⟩ := g.centered.toNormal.horizontal_data
  have hv (t : K) (ht : t ≠ 0) : (row T).rootMultiplicity t ≤ 10 := by
    have ht' := Cover.two_orders w.ne ht
    rw [w.degree,w.order_zero g.centered] at ht'
    change (row T).rootMultiplicity t + 60 ≤ 75 at ht'
    obtain ⟨α,_,ha,_,hf,_⟩ := w.powers
    have hd := h.step_root (w.minimal.horizontal w.left) ha hf w.ne t
    by_contra! hh
    have he : (row T).rootMultiplicity t = 15 := by omega
    have hs := HorizontalStep.permitted h w (t := t) (by omega) (by omega)
    rw [he] at hs
    exact (by decide +kernel : HorizontalStep.initial (denominator 5 3) 15 25 = false).symm.trans hs
      |> Bool.false_ne_true
  obtain ⟨a,ha,ho,hl⟩ := h.orbit_bound (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,J,hf,hp,hq,hs⟩ := PairColumns.series_character h
    (w.minimal.horizontal w.left) (by decide) (e := 10) rfl
  have hc : RamifiedNine.Pair U V (GD.unitLeading (col H)) a J :=
    ⟨hf,ha,ho,hl,(rootMultiplicity_pos hf.monic.ne_zero).mp (Cover.positive_zero h).1,hp,hq 1⟩
  have hr := PairColumns.only w Below.start hs
    (fun t ht => by have := hv t ht; omega) (by decide) (k := 3) (by decide) (by decide)
    (i := 5) (N := 256) (by decide) (by decide) (fun hw => hc.delay hw)
  have hu := PairColumns.only w (Below.succ Below.start hr) hs
    (fun t ht => by have := hv t ht; omega) (by decide) (k := 3) (by decide) (by decide)
    (i := 5) (N := 256) (by decide) (by decide) (fun hw => hc.delay hw)
  exact hc.signal (hs.read hu (by decide) w.top_orders.1 (by decide))

end J2.ThreeHundred
