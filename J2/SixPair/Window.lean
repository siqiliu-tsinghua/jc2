module

public import J2.SixPair.Whole

/-! # Widths and corrected cusp at either of the two opposite centers -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Poles Residue Pivot

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}
  {n m e l p : ℕ}

structure Window (U V : Plane K) (z : K) : Prop where
  order : (border U).rootMultiplicity z = 14
  first : Bound (inward 1 1) (center z U) (-14)
  second : Bound (inward 1 1) (center z V) (-21)

theorem width (hp : Bound (axis 0) (subst (x K) (shiftY 1 z) P) m)
    (hd : n = 2*m) : Bound (inward 1 1) (center z (retreat 1 1 n P)) (-(m:ℤ)) := by
  rw [retreat,Nat.cast_one,← reindex_shear (l := 1) (by decide)]
  intro d h
  obtain ⟨u,hu,rfl⟩ := reindex_hit h
  have hh := hp _ hu
  rw [wt_axis] at hh
  rw [wt_inward,idx_left,idx_right,wt_dir]
  omega

theorem Frame.window [CharZero K] [IsAlgClosed K] (h : Frame 1 P Q R f J)
    (ho : (faceCol (dir 1 1) 28 P).rootMultiplicity z = 14) :
    Window (retreat 1 1 28 P) (retreat 1 1 42 Q) z := by
  have hp : Level (dir 1 1) P 28 := h.table.first
  have hg : Frame 1 _ _ _ f J :=
    ⟨h.shear (l := 1) (by decide) (by decide) z,h.toSites⟩
  obtain ⟨h₁,h₂⟩ := hg.order_cap (by
    have h₀ := OuterOrders.diagonal_shift (z := 0) hp z (by
      rw [zero_add]
      change (faceCol (dir 1 1) 28 P).rootMultiplicity z ≠ 0
      rw [ho]; decide)
    norm_num at h₀
    exact h₀.trans ho)
  refine ⟨?_,width (m := 14) h₁ rfl,width (m := 21) h₂ rfl⟩
  have hx : Bound (dir 1 1) P 28 := hp
  simp only [retreat,Nat.cast_one,Nat.cast_ofNat,hx.border_reindex]
  exact ho

namespace Window
variable (h : Window U V z)
include h

theorem lower (v : K) : Bound (inward 1 1) (center z (delta v 28 U V)) (-42) := by
  rw [delta,map_sub,map_sub,map_mul,map_mul,map_pow,map_pow,map_pow,
    show center z (MvPolynomial.C v) = MvPolynomial.C v from subst_C _ _ _,
    show center z (x K) = x K from subst_x _ _]
  exact ((h.second.pow 2).sub (h.first.pow 3)).sub
    ((((bound_x K (inward 1 1)).pow 28).mul h.first).C_mul v)

theorem read (v : K) :
    move z 1 1 42 (delta v 28 U V) = delta v 0 (move z 1 1 14 U) (move z 1 1 21 V) := by
  have hx := ((bound_x K (inward 1 1)).pow 28).reindex_mul h.first 1
  rw [SevenOrbit.index_x (n := 0) (by decide)] at hx
  have ht : reindex (inward 1 1) (-42) 1 (center z V^2 - center z U^3) =
      move z 1 1 21 V^2 - move z 1 1 14 U^3 := by
    rw [map_sub]
    exact congrArg₂ (· - ·) (h.second.reindex_pow 1 2) (h.first.reindex_pow 1 3)
  change reindex (inward 1 1) (-42) 1 (center z (delta v 28 U V)) = _
  have hc : center z (delta v 28 U V) =
      center z V^2-center z U^3-MvPolynomial.C v*(x K^28*center z U) := by
    simp [delta,center]
  rw [hc,map_sub,ht,reindex_C_mul,delta]
  exact congrArg (fun L => move z 1 1 21 V^2 - move z 1 1 14 U^3 - MvPolynomial.C v*L) hx

end Window

end J2.SixPair
