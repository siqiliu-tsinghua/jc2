module

public import J2.FourHundred.Table
public import J2.FourHundred.SixPairs
import J2.RatioMoment.Balance
import J2.Residue.Select
import J2.Residue.Passage
import J2.Residue.Single
import J2.Poles.BoxMoment
import J2.Path.SingleOrbit

/-! # The sixfold point with three pairs of simple descendants -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem Six.local_value (h : Face 5 8 10 4 10 P Q f J) (hz : f.rootMultiplicity z = 6)
    (hl : ∀ t : K, t ≠ z → f.rootMultiplicity t ≤ 2)
    (hi : i ≤ 32) (hv : AtIndex P Q 50 512 i v) :
    Value (center z P) (center z Q) 30 512 i v := by
  obtain ⟨B,R,hb,rfl⟩ := hv
  have he (w : K) : (border B).rootMultiplicity w = 5*f.rootMultiplicity w := by
    rw [hb.full_order (by decide) (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)
      (by rw [h.first,natDegree_pow,h.degree]),h.first,order_pow h.monic.ne_zero]
  refine hb.select_power (by rw [he,hz]) (by decide) (by decide) (by omega) h.source.single ?_
  intro w hw _
  have hp := hl w hw
  rw [he]
  constructor
  · omega
  push_cast
  nlinarith

theorem track12 (g : Routed P Q H z 5 8 40 10 40 10 5 1 10 4 6 ⟨40,5,[]⟩) :
    False := by
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,J,h,ht⟩ := RatioMoment.series g.toBranch (hT.minimal.horizontal hT.left)
    (by decide : 0 < 1*(5*10)) (p := 1) (e := 35) rfl
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 2) (by decide) (by decide +kernel)
  have hp : Cluster.Parent (center (z^5) U) 5 10 2 :=
    Cluster.index (D := 10) (l := [6]) h.monic.ne_zero (by decide : 0 < 5) one_ne_zero
      (z^5) (by rw [border_center,h.first,pow_comp,map_one,one_mul])
      (by simp only [List.mem_singleton]; rintro _ rfl; exact ⟨_,hz⟩)
  have he {i : ℕ} {v : K} (hi : i ≤ 32) (hv : AtIndex U V 50 512 i v) : v = 0 ↔ i < 32 :=
    Six.critical (h.chart hz (by decide)) hp (Six.local_value h hz hl hi hv) hi
  have hr : NullResidue (P^1) (y K^0*Q^1) (1*(5*10)) := by
    refine RatioMoment.only hT (by decide) (hT.only_center g.centered (by decide))
      (hT.order_zero g.centered) (by decide) (by decide) (Below.of_monomials fun j hj => by omega)
      ht (by decide) (by decide : 32 < 512) (by decide) ?_
    intro D W hw
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [slice_coeff]
    rw [pow_one,pow_one,pow_zero,one_mul] at hw
    exact (he (by omega : i ≤ 32) ⟨D,W,hw,rfl⟩).mpr hi
  have hv := ht.read hr (by decide) (by rw [pow_one,one_mul]; exact hT.top_orders.1)
    (by decide : 32 < 512)
  rw [pow_one,pow_one,pow_zero,one_mul] at hv
  exact (lt_irrefl 32) ((he (by decide) hv).mp rfl)

end J2.FourHundred
