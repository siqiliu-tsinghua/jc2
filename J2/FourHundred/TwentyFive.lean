module

public import J2.FourHundred.Table
public import J2.FourHundred.SevenDirect
import J2.RatioMoment.Balance
import J2.Poles.BoxMoment
import J2.Residue.Single

/-! # Three low moments with an additional horizontal mass of fifteen -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem twentyFiveSix (g : Routed P Q H z 3 4 75 25 60 25 5 2 5 3 7 ⟨60,5,[]⟩) :
    False := by
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨a,b,J,ha,hb,h⟩ := Cover.face_coordinates g.toBranch
  obtain ⟨w,hw,hr,hl⟩ := g.toBranch.orbit_bound (l := 1) (by decide) (by decide +kernel)
  apply SevenPair.direct h
    (Cover.from_mixed g.edge.pos g.leading_left.bound a)
    (Cover.from_mixed g.edge.pos g.leading_right.bound b) hw hr hl
  have ho (x : K) (hx : 0 < (GD.unitLeading (col H)).rootMultiplicity x) :
      (GD.unitLeading (col H)).rootMultiplicity x = 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity x = 7 := by
    by_cases hh : x^2 = w^2
    · exact Or.inr (hr x hh)
    exact Or.inl (le_antisymm (hl x hh) hx)
  have ht : PairColumns.Series (P^1) (Q^1) (_^1) (_^1) (1*(3*25)) 5 2 10 :=
    RatioMoment.powers_series (hT.minimal.horizontal hT.left)
      g.leading_left.bound g.leading_right.bound g.edge.pos ha hb h.power_top
      (n := 1) (p := 1) (e := 10) (by decide) rfl
  have hv (j : ℕ) (hj : j ≤ 2) : NullResidue (P^1) (y K^j*Q^1) (1*(3*25)) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      refine RatioMoment.only hT (by decide) (hT.only_center g.centered (by decide))
        (M := 60) (hT.order_zero g.centered) (by decide) (by decide)
        (Below.of_monomials fun i hi => ih i hi (by omega))
        ht (by decide) (by decide : 6 < 128) (by omega) ?_
      intro D W hw
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [slice_coeff]
      rw [pow_one,pow_one,one_mul] at hw
      exact SevenPair.before h ho hi ⟨D,W,hw,rfl⟩
  intro j hj
  simpa only [pow_one,one_mul] using ht.read (hv j hj) (by decide)
    (by rw [pow_one,one_mul]; exact hT.top_orders.1) (by decide : 6 < 128)

end J2.FourHundred
