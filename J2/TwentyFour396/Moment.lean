module

public import J2.TwentyFour396.Simple
public import J2.RatioMoment.Reverse
public import J2.Residue.Passage
public import J2.Residue.Select
public import J2.Residue.Single
import J2.OneForty.Positions

/-! # The nineteenth coefficient at the single horizontal centre -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial Residue Poles PairColumns

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

theorem local_value (h : Face 3 4 9 2 27 P Q f J) (hz : f.rootMultiplicity z = 24)
    (hi : i ≤ 19) (hv : AtIndex Q (P^2) 108 1024 i v) :
    Value (center z Q) ((center z P)^2) 96 1024 i v := by
  obtain ⟨B,R,hb,rfl⟩ := hv
  have he (w : K) : (border B).rootMultiplicity w = 4*f.rootMultiplicity w := by
    rw [hb.full_order (by decide) (by rw [h.second]; exact pow_ne_zero _ h.monic.ne_zero)
      (by rw [h.second,natDegree_pow,h.degree]),h.second,order_pow h.monic.ne_zero]
  rw [← map_pow]
  refine hb.select_power (by rw [he,hz]) (by decide) (by decide) (by omega)
    (h.source.swap.power 2) ?_
  intro w hw _
  have hl := other_order h.monic.ne_zero hz hw
  rw [h.degree] at hl
  rw [he]
  have hp : f.rootMultiplicity w ≤ 3 := by omega
  constructor
  · omega
  push_cast
  nlinarith

theorem forbid (h : Horizontal U V T 3 4 72 27) (hc : Centered U V 3 4 72 27 72)
    (ht : Series (V^1) (U^2) (Q^1) (P^2) (1*(4*27)) 3 1 21)
    (g : Face 3 4 9 2 27 P Q f J) (hz : f.rootMultiplicity z = 24)
    (he : ∀ {i : ℕ} {v : K}, Value (center z Q) ((center z P)^2) 96 1024 i v →
      i ≤ 19 → (v = 0 ↔ i < 19)) : False := by
  have hr : NullResidue (V^1) (y K^0*U^2) (1*(4*27)) := by
    refine RatioMoment.right_only h (by decide) (h.only_center hc (by decide))
      (h.order_zero hc) (by decide) (by decide) (Below.of_monomials fun j hj => by omega)
      ht (by decide) (by decide : 19 < 1024) (by decide) ?_
    intro D W hw
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [slice_coeff]
    rw [pow_one,pow_zero,one_mul,one_mul] at hw
    exact (he (local_value g hz (by omega : i ≤ 19) ⟨D,W,hw,rfl⟩) (by omega)).mpr hi
  have hv := ht.read hr (by decide) (by rw [pow_one,one_mul]; exact h.right_orders.1)
    (by decide : 19 < 1024)
  rw [pow_one,pow_zero,one_mul,one_mul] at hv
  exact (lt_irrefl 19) ((he (local_value g hz (by decide) hv) (by decide)).mp rfl)

end J2.TwentyFour396
