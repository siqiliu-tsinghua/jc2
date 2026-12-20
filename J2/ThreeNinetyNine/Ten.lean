module

public import J2.ThreeNinetyNine.Table
public import J2.PowerTrace.Budget
import J2.GD.Terminal
import J2.GD.Jet.Truncate
import J2.SevenTen.Nonzero

/-! # The second coefficient of the tenfold root at height fifteen -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyNine
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical

theorem track4 (g : Routed P Q H z 5 7 42 15 42 15 3 1 3 2 10 ⟨42,3,[]⟩) : False := by
  obtain ⟨U,V,W,f,J,h⟩ := full_class g.toBranch (γ := 4) rfl rfl (l := 1)
    (by decide) (by decide) (by decide +kernel)
  have hc : (group f 10).card ≤ 1 := by have := h.count; omega
  have hv := h.ratio (p := 4) (q := 3) (i := 4) (N := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (E := 285) rfl (F := 399) rfl (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 2 7) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨A,B,T,x,t,hd,h₀,hdiv⟩ := h.read_ratio hv
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 2 7) rfl (d := 1) rfl (by decide)
    (w := 3) rfl (by decide)
  obtain ⟨F,G,hh⟩ := t.compress (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (q := 17) rfl
  obtain ⟨c,hc',he⟩ := hh.bracket
  have ha := hh.small.low
  have hb := hh.large.low
  have hz := GD.theta_le 7 5 F G
  rw [he,natDegree_C_mul hc',natDegree_X_pow] at hz
  obtain ⟨l,hl,hdeg⟩ := GD.jet_truncate 1 (by decide : 0 < 5) (by decide : 0 < 36)
    (show F.eval 0 = 1 by rw [← coeff_zero_eq_eval_zero,hh.small.base])
  have hn := SevenTen.Certificate.nonzero (by omega) (by omega)
    hh.small.base hh.large.base hc' he hl hdeg
  exact hn.nu (hh.missing (p := 3) (j := 4) (d := 2) (w := 3)
    (by decide) (by decide) (by decide) rfl rfl hd h₀ hdiv (hl.lower (by decide)))

end J2.ThreeNinetyNine
