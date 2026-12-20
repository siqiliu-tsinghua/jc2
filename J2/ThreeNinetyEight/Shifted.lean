module

public import J2.ThreeNinetyEight.Table
public import J2.ThreeNinetyEight.ThirdJet
import J2.RatioMoment.Selected
import J2.Path.SingleOrbit
import J2.Cover.Full

/-! # The shifted sevenfold root of slope fourteen ninths -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical

theorem track11 (g : Routed P Q H z 4 9 33 11 33 11 4 1 11 3 7 ⟨33,11,[]⟩) : False := by
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 3) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 5) rfl rfl
  have hs := RatioMoment.of_data h hz hl (by decide) (by decide : 0 < 2) 1
    (by decide) (by decide) (by decide) (by decide)
  have hc : (group (GD.unitLeading (col H)) 7).card ≤ 1 := by
    have := MomentOrder.group_bound (GD.unitLeading (col H)) 7
    rw [h.degree] at this
    omega
  have hm : ∀ x, (GD.unitLeading (col H)).rootMultiplicity x ≤ 3 ∨
      (GD.unitLeading (col H)).rootMultiplicity x = 7 := by
    intro x
    by_cases he : x = z^4
    · exact .inr (he.symm ▸ hz)
    exact .inl (hl x he)
  have hv := RatioMoment.quiet_group h.toFace hs.window hm (i := 14) (N := 200)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 14 9) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨A,B,T,x,t,hd,h₀,hdiv⟩ := hs.read_of_quiet
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 14 9) rfl (d := 1) rfl (by decide)
    (w := 1) rfl (by decide) (by decide) hv
  obtain ⟨F,G,hh⟩ := t.compress (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (q := 10) rfl
  obtain ⟨L,hl,hl'⟩ := GD.jet_truncate 1 hh.rp (by decide : 0 < 1+1) hh.jet.base
  have hn := hh.jet_nonzero (m := 3) (n := 7) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 29) (by decide) (by decide) (by decide) hl hl' ThirdJet.test
  exact hn (hh.missing (p := 1) (j := 2) (d := 1) (w := 1) (by decide) (by decide)
    (by decide) rfl rfl hd h₀ hdiv hl)

end J2.ThreeNinetyEight
