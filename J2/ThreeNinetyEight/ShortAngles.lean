module

public import J2.ThreeNinetyEight.Table
public import J2.PowerTrace.Budget
import J2.ThreeNinetyEight.SevenJet
import J2.ThreeNinetyEight.FiveJet

/-! # Nonzero coefficients at the compressed terminal angles -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical

theorem track4 (g : Routed P Q H z 7 12 24 9 24 9 3 1 3 2 7 ⟨24,3,[]⟩) : False := by
  obtain ⟨U,V,W,f,J,h⟩ := full_class g.toBranch (γ := 4) rfl rfl (l := 1)
    (by decide) (by decide) (by decide +kernel)
  have hc : (group f 7).card ≤ 1 := by have := h.count; omega
  have hv := h.ratio (p := 5) (q := 3) (i := 5) (N := 216)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (E := 231) rfl (F := 396) rfl (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 5 12) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨A,B,T,x,t,hd,h₀,hdiv⟩ := h.read_ratio hv
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 5 12) rfl (d := 1) rfl (by decide)
    (w := 4) rfl (by decide)
  obtain ⟨F,G,hh⟩ := t.compress (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (q := 11) rfl
  obtain ⟨L,hl,hl'⟩ := GD.jet_truncate 1 hh.rp (by decide : 0 < 1+1) hh.jet.base
  have hn := hh.jet_nonzero (m := 4) (n := 7) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 53) (by decide) (by decide) (by decide) hl hl' SevenJet.test
  exact hn (hh.missing (p := 3) (j := 5) (d := 1) (w := 4) (by decide) (by decide)
    (by decide) rfl rfl hd h₀ hdiv hl)

theorem track7 (g : Routed P Q H z 9 11 28 8 28 8 4 1 4 3 5 ⟨28,4,[]⟩) : False := by
  obtain ⟨U,V,W,f,J,h⟩ := full_class g.toBranch (γ := 5) rfl rfl (l := 1)
    (by decide) (by decide) (by decide +kernel)
  have hc : (group f 5).card ≤ 1 := by have := h.count; omega
  have hv := h.ratio (p := 6) (q := 5) (i := 7) (N := 440)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (E := 324) rfl (F := 396) rfl (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 7 9) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨A,B,T,x,t,hd,h₀,hdiv⟩ := h.read_ratio hv
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 7 9) rfl (d := 1) rfl (by decide)
    (w := 3) rfl (by decide)
  obtain ⟨F,G,hh⟩ := t.compress (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (q := 11) rfl
  obtain ⟨L,hl,hl'⟩ := GD.jet_truncate 1 hh.rp (by decide : 0 < 1+1) hh.jet.base
  have hn := hh.jet_nonzero (m := 5) (n := 6) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 59) (by decide) (by decide) (by decide) hl hl' FiveJet.test
  exact hn (hh.missing (p := 5) (j := 6) (d := 1) (w := 3) (by decide) (by decide)
    (by decide) rfl rfl hd h₀ hdiv hl)

end J2.ThreeNinetyEight
