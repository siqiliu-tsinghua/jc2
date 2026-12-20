module

public import J2.FourHundred.Table
public import J2.RatioMoment.Single
import J2.ThreeSixty.Thirteen
import J2.GD.LinearResidue

/-! # Taylor weights at the isolated threefold and thirteenfold places -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track4 (g : Routed P Q H z 3 16 20 5 20 5 5 1 5 4 3 ⟨20,5,[]⟩) : False := by
  obtain ⟨U,V,f,J,x,h⟩ := RatioMoment.input g.toBranch g.centered
    (by decide) (by decide) rfl (n := 10) (p := 2) (e := 15) rfl
    (by decide) (by decide) (l := 1) (by decide) (by decide) (by decide +kernel)
  obtain ⟨A,B,T,y,t,hd,h₀,hdiv⟩ := h.read_single (i := 13) (N := 314)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 13 8) rfl (d := 1) rfl (by decide)
    (w := 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  exact GD.linear_residue (q := 7) (d := 1) (w := 1) (p := 2) (j := 10) (e := 2)
    t.da t.db t.first t.second t.eqn (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) rfl hd hdiv h₀

theorem track17 (g : Routed P Q H z 2 5 60 20 52 20 3 1 8 2 13 ⟨52,4,[]⟩) : False := by
  obtain ⟨U,V,f,J,x,h⟩ := RatioMoment.input g.toBranch g.centered
    (by decide) (by decide) rfl (n := 2) (p := 1) (e := 11) rfl
    (by decide) (by decide) (l := 3) (by decide) (by decide) (by decide +kernel)
  obtain ⟨A,B,T,y,t,hd,h₀,hdiv⟩ := h.read_single (i := 9) (N := 200)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 3 5) rfl (d := 1) rfl (by decide)
    (w := 1) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  exact ThreeSixty.ThirteenCert.pole t (by norm_num [h.jn]) hd h₀ hdiv

end J2.FourHundred
