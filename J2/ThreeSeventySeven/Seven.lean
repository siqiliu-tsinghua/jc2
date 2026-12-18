module

public import J2.ThreeSeventySeven.Rows
public import J2.RatioMoment.Reverse
public import J2.Seven360.Cubic.Exclude
public import J2.Seven360.Cubic.Pair

/-! # Switched moments for the sevenfold poles at height fifteen -/

@[expose] public section
noncomputable section
namespace J2.ThreeSeventySeven
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}
open Seven360 PairColumns

theorem seven (g : Routed P Q H z 3 5 60 15 42 15 3 1 3 2 7 ⟨42,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hl (t : K) (ht : t ≠ 0) : (row T).rootMultiplicity t ≤ 15 :=
    (other_rows h g (.inl rfl) t ht).trans (by decide)
  obtain ⟨U,V,J,hf,ser⟩ := RatioMoment.right_series g.toBranch
    (h.minimal.horizontal_right h.right)
  have hs := Cubic.simple g.toBranch (by decide) rfl
  have ht : Series (Q^1) (P^2) (V^1) (U^2) (1*(5*15)) 3 1 6 := ser (n := 1) (p := 2) (e := 6) (by decide) rfl
  have hv (j : ℕ) (hj : j ≤ 3) : NullResidue (Q^1) (y K^j*P^2) (1*(5*15)) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      refine RatioMoment.right_only h (by decide) hl (M := 42) (h.order_zero g.centered)
        (by decide) (by decide) (Below.of_monomials fun i hi => ih i hi (by omega))
        ht (by decide) (by decide : 4 < 300) (by omega) ?_
      intro D W hw
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [slice_coeff]
      rw [pow_one,one_mul] at hw
      exact Cubic.early hf hs (by decide) hi ⟨D,W,hw,rfl⟩
  have hw : Cubic.Low U V 15 3 := by
    intro j hj
    simpa only [pow_one,one_mul] using ht.read (hv j hj) (by decide)
      (by rw [pow_one,one_mul]; exact h.right_orders.1) (by decide : 4 < 300)
  obtain ⟨_,_,_,_,a,b,_⟩ := Cubic.witness hf (by decide)
    ((GD.unit_order g.col_ne _).trans g.col_order) hs hw (by decide)
  exact a.impossible b

end J2.ThreeSeventySeven
