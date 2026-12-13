module

public import J2.TwoHundred.Input
public import J2.Poles.Translate
public import J2.Residue.Partner

/-! # The coefficient of order 21 in P²/Q controls both total degrees -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R S : Plane K} {J : K} {f : Polynomial K}

theorem monic_right (h : Input P Q R f J) : MonicY Q 40 :=
  ⟨h.table.second.axis_of_level (by decide : 0 < (6:ℤ)),
    Double.monic_slice (γ := 6) (n := 4) (m := 10) (P := Q) (by rw [Level,dir_one]; exact h.table.second) h.second h.monic h.degree⟩

theorem square (h : Input P Q R f J) : ∃ S, Table Q (P^2) S 40 (30*2) 6 := by
  apply table (monic_right h) (by decide) (by decide) h.table.second
  exact (h.table.first.pow 2).mono (by decide)

theorem sharp [CharZero K] [IsAlgClosed K] (h : Input P Q R f J)
    (t : Table Q (P^2) S 40 (30*2) 6) (he : entry S 21 39 ≠ 0) :
    ∃ U V W, Input U V W f J ∧ Level (dir 1 1) U 30 := by
  obtain ⟨_,h'⟩ := table (monic_right h) (by decide) (by decide) h.table.second h.table.first
  obtain ⟨V,U,⟨W,hw⟩,hv⟩ := h'.power_lower t (E := 40) (F := 30)
    (G := 200) (H := 150) (d := 105) (l := 1) (k := 6)
    (by decide) h.source.swap (by decide) rfl rfl (by decide) he rfl (by decide) rfl
    (fun V U => ∃ W, Input U V W f J) ⟨R,h⟩
    (by rintro V U a z ha ha' ⟨T,ht⟩; exact ⟨_,ht.shear (by omega) ha' z⟩)
    (by decide) le_rfl (by rw [Level,dir_one]; exact h.table.second)
  refine ⟨U,V,W,hw,hw.source.swap.partner_level hv (by decide) ?_ (by decide)⟩
  apply MvPolynomial.mem_support_iff.mpr
  rw [← border_coeff,hw.second]
  have hn := leadingCoeff_ne_zero.mpr (hw.monic.pow 4).ne_zero
  rw [← coeff_natDegree,natDegree_pow,hw.degree] at hn
  exact hn

end J2.TwoHundred
