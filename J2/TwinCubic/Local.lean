module

public import J2.TwinCubic.Reduction
public import J2.Cluster.Forced
public import J2.Poles.TriplePair
public import J2.Residue.TwoValues
public import J2.Poles.Face

/-! # The simple root forces a direct terminal chart at each triple root -/

@[expose] public section
noncomputable section
namespace J2.TwinCubic
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K]
    {a b c d e p q r s t u v w z x y J : K}
    {M G H S f : K[X]}

variable [IsAlgClosed K] {P Q B R : Plane K}

theorem value (h : Face 3 4 9 8 9 P Q f J)
    (hs : f.rootMultiplicity t = 1) (hz : f.rootMultiplicity z = 3)
    (hv : Value (center z P) (center z Q) 9 75 11 v) :
    TripleLaw (J/3) (amplitude f 3 z) v := by
  have hp : Parent (center z P) 3 9 1 :=
    parent_of_order (by decide) h.monic.ne_zero h.first (dvd_of_eq hs) z
  obtain ⟨U,V,path,h',u⟩ := (h.chart hz (by decide)).forced_grid hp (grid_one _) (grid_one _)
    (by decide +kernel) (by decide : Nat.Coprime 11 4) rfl
  obtain ⟨g,he,hg⟩ := order_factor h.monic.ne_zero z
  rw [hz] at he
  have hw := u.endForm h' path h.first h.second (h.centered z) he (d := 3) rfl
    (by decide) rfl
  obtain ⟨T,hT,hr,ht⟩ := (hv.shifts (by decide) path).leading (by decide)
    u.ap u.bp u.first u.second (by decide) (by decide) hw.da
  rw [amplitude_factor he]
  have hh : EndForm 3 4 3 4 (initialCol U 11 4 9) (initialCol V 11 4 12) (g.eval z)
      (4*(J/3)) := by
    convert hw using 1
    push_cast
    ring
  exact (Triple.presentation hh hg hT hr ht).1.law

theorem isolated (h : Face 3 4 9 8 9 P Q f J)
    (hw : Piece P Q B R 27 75) (hb : border B = f^3) (he : entry R 11 26 = 0)
    (hs : f.rootMultiplicity t = 1) (hz : f.rootMultiplicity z = 3)
    (hl : ∀ x, x ≠ z → f.rootMultiplicity x ≤ 1) : False := by
  have hv := hw.select (z := z) (k := 9) (i := 11)
    (by rw [hb,order_pow h.monic.ne_zero,hz]) (by decide) (by decide) (by decide)
    h.source (by
      intro x hx _
      have := hl x hx
      rw [hb,order_pow h.monic.ne_zero]
      constructor <;> omega)
  exact (value h hs hz hv).ne (div_ne_zero h.jn (by norm_num)) he

theorem opposite (h : Face 3 4 9 8 9 P Q f J)
    (hw : Piece P Q B R 27 75) (hb : border B = f^3) (he : entry R 11 26 = 0)
    (hs : f.rootMultiplicity t = 1) (hz : f.rootMultiplicity a = 3)
    (hb' : f.rootMultiplicity b = 3) (hne : a ≠ b)
    (hl : ∀ x, x ≠ a → x ≠ b → f.rootMultiplicity x ≤ 1) : False := by
  obtain ⟨v,hv,hv'⟩ := hw.opposing (m := 9) (r := 3) hb h.monic h.degree hz hb' hne hl
    (by decide) (by decide) (by decide) (i := 11) (by decide) h.source (by decide) (by decide) he
  obtain ⟨S,hS⟩ := h.clock
  exact paired hS h.monic h.degree hz hb' hne hl (div_ne_zero h.jn (by norm_num))
    (value h hs hz hv) (value h hs hb' hv')

end J2.TwinCubic
