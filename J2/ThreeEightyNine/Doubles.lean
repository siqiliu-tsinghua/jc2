module

public import J2.DoubleTests.Exclude
public import J2.Cover.Full
public import J2.MomentOrder.Ceiling

/-! # The three vanishing moments for the double roots at (220,385) -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical

theorem early (h : Face 4 7 5 4 10 P Q f J) (r : DoubleTests.Roots f)
    (hi : i < 17) (hw : AtIndex P (G*Q) (4*10) 80 i v) : v = 0 := by
  obtain ⟨w,he,hr⟩ := hw.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by omega)
  rw [← he]
  refine Finset.sum_eq_zero fun t hm => ?_
  have hp := (GD.root_mem h.monic.ne_zero).mp hm
  have ht := hr t ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  by_cases hn : f.rootMultiplicity t = 2
  · rw [hn] at ht
    exact weight_early (h.chart hn (by decide)) (a := 17) (b := 7)
      (by decide +kernel) (by decide) rfl (by omega) (by decide) ht
  rw [show f.rootMultiplicity t = 1 by have := r.small t; omega] at ht
  obtain ⟨_,_,hu,hq,hv⟩ := ht
  by_contra hx
  have := hu.power_weight (by decide) hq (by omega : i+2*(4*5) < 80)
    (hv.trans_ne hx) ((h.source.multiple G).centered t) (by decide)
  omega

theorem track1 (g : Routed P Q H z 4 7 45 10 45 10 5 1 5 4 2 ⟨45,5,[]⟩) : False := by
  have r := DoubleTests.roots g.toBranch (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 6) rfl rfl
  apply r.exclude h.toFace rfl (by decide) (by decide) (by decide) (l := 3)
    (by decide) (by decide +kernel) (a := 17) (b := 7) (by decide) (.inl rfl)
    rfl rfl (i := 17) rfl (N := 80) (by decide) (by decide) (by decide)
  intro j hj
  refine ⟨vertical (X^j),0,by simp,fun _ => rfl,?_⟩
  refine MomentOrder.top_test h.table (by decide) (by decide) h.source (by decide)
    (E' := 220) rfl (F' := 385) rfl (by decide) (natDegree_X_pow _) (monic_X.pow _)
    (by omega) ?_
  intro p hp i hi
  exact ⟨X^p,monic_X.pow _,natDegree_X_pow _,fun _ => early h.toFace r (by omega)⟩

end J2.ThreeEightyNine
