module

public import J2.FourHundred.Table
public import J2.RatioMoment.Single
import J2.FourHundred.EightJet
import J2.Cluster.Forced

/-! # The second coefficient of the square root at an eightfold place -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track27 (g : Routed P Q H z 2 5 65 15 65 15 5 1 10 4 8 ⟨65,5,[]⟩) : False := by
  obtain ⟨U,V,f,J,x,h⟩ := RatioMoment.input g.toBranch g.centered
    (by decide) (by decide) rfl (n := 2) (p := 1) (e := 15) rfl
    (by decide) (by decide) (l := 2) (by decide) (by decide) (by decide +kernel)
  have hp := Cluster.parent_of_order (D := 10) (by decide : 0 < 2) h.monic.ne_zero h.first
    (show f.rootMultiplicity x ∣ 8 by rw [h.root]) x
  obtain ⟨_,_,path,hc,tie⟩ := (h.chart h.root (by decide)).forced_grid hp
    (grid_one _) (grid_one _) (by decide +kernel) (by decide : Nat.Coprime 6 5) rfl
  obtain ⟨A,B,T,y,t,hd,h₀,hdiv⟩ := h.read_single_at (i := 12) (N := 200)
    (by decide) (by decide) path hc tie rfl (d := 2) rfl (by decide)
    (w := 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨F,G,hh⟩ := t.compress (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (q := 11) rfl
  obtain ⟨L,hl,hl'⟩ := GD.jet_truncate 1 hh.rp (by decide : 0 < 2+1) hh.jet.base
  have hn := hh.jet_nonzero (m := 3) (n := 8) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 17) (by decide) (by decide) (by decide) hl hl' EightJet.test
  exact hn (hh.missing (p := 1) (j := 2) (d := 2) (w := 1) (by decide) (by decide)
    (by decide) rfl rfl hd h₀ hdiv hl)

end J2.FourHundred
