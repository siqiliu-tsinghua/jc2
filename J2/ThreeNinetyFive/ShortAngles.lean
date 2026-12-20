module

public import J2.ThreeNinetyFive.Table
public import J2.PowerTrace.Budget
import J2.ThreeNinetyFive.ElevenJet

/-! # Nonzero coefficients at the compressed terminal angles -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical

theorem track2 (g : Routed P Q H z 2 7 40 16 40 16 3 1 8 2 11 ⟨40,4,[]⟩) : False := by
  obtain ⟨U,V,W,f,J,h⟩ := full_class g.toBranch (γ := 4) rfl rfl (l := 3)
    (by decide) (by decide) (by decide +kernel)
  have hc : (group f 11).card ≤ 1 := by have := h.count; omega
  have hv := h.ratio (p := 3) (q := 1) (i := 10) (N := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (E := 112) rfl (F := 392) rfl (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 5 7) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨A,B,T,x,t,hd,h₀,hdiv⟩ := h.read_ratio hv
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 5 7) rfl (d := 1) rfl (by decide)
    (w := 2) rfl (by decide)
  obtain ⟨F,G,hh⟩ := t.compress (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (q := 14) rfl
  obtain ⟨L,hl,hl'⟩ := GD.jet_truncate 1 hh.rp (by decide : 0 < 2+1) hh.jet.base
  have hn := hh.jet_nonzero (m := 3) (n := 11) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 23) (by decide) (by decide) (by decide) hl hl' ElevenJet.test
  exact hn (hh.missing (p := 1) (j := 3) (d := 2) (w := 2) (by decide) (by decide)
    (by decide) rfl rfl hd h₀ hdiv hl)

end J2.ThreeNinetyFive
