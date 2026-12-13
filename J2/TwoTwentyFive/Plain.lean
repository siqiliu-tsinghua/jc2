module

public import J2.GD.LinearResidue
public import J2.Cover.Single
public import J2.Cover.Full
public import J2.Cover.Cyclic

/-! # The first pole of the two conjugate triples -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive
open Polynomial Poles Residue

namespace Fourth
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {f : Polynomial K} {J z : K}

theorem ordinary (h : Chart P Q 2 5 9 7 3) (hv : Value P Q 6 120 28 0) : False := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (a := 14) (b := 5) (by decide +kernel) (by decide) rfl
  obtain ⟨J,hn,hj⟩ := h'.equation
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  have he := t.end_eqn hj (d := 3) rfl (by decide) rfl
  obtain ⟨R,hd,hr,hdiv⟩ := (hv.shifts (by decide) path).leading (by decide)
    t.ap t.bp t.first t.second rfl (by decide) ha
  exact GD.linear_residue (A := initialCol U 14 5 6) (B := initialCol V 14 5 15)
    (q := 4) (d := 2) (w := 0) (p := 1) (j := 1) (e := 3)
    ha hb (fun _ => t.first.initial_gap t.coprime) (fun _ => t.second.initial_gap t.coprime)
    he (by norm_num [hn]) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl (by decide) rfl hd
    (by simpa using hdiv) (hr.trans (zero_mul _))

theorem plain (h : Data 2 5 9 7 9 11 P Q R f J) (hu : Cover.Character 9 2 18 P)
    (hv : Cover.Character 9 2 45 Q) (hn : z ≠ 0) (hz : ∀ t, t^2 = z^2 → f.rootMultiplicity t = 3)
    (hl : ∀ t, t^2 ≠ z^2 → f.rootMultiplicity t ≤ 1) (h₀ : 0 < f.rootMultiplicity 0) :
    entry R 28 17 ≠ 0 := by
  intro he
  apply ordinary (h.chart (hz z rfl) (by decide))
  refine Cover.orbit_zero (h.table.forward 120) h.first h.monic h.degree
    ((rootMultiplicity_pos h.monic.ne_zero).mp h₀) (by decide) hu hv (by decide)
    (a := 1) (by decide) (by decide) (by decide) (by decide) hn (hz z rfl) hz ?_ he
  intro w hw ha
  rw [show f.rootMultiplicity w = 1 by have := hl w ha; omega]
  rintro v ⟨_,_,hr,hb,hh⟩
  by_contra hx
  exact absurd (hr.weight (by decide) hb (by decide : 28+2*(2*9) < 120)
    (hh.trans_ne hx) (h.source.centered w) (by decide)) (by decide)

end Fourth

end J2.TwoTwentyFive
