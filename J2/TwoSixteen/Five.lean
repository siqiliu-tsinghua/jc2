module

public import J2.NinetyNine.EightTerminal
public import J2.Poles.Angle
public import J2.Poles.Forced
public import J2.Residue.Select

/-! # Nonvanishing at the inner fivefold point of degree 216 -/

@[expose] public section
noncomputable section
namespace J2.TwoSixteen
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K} {N : ℕ}

/-- The final fivefold chart has terminal slope three, even if earlier
integer translations were necessary. Its leading remainder cannot be short. -/
theorem five (h : Chart P Q 2 3 16 8 5) (hv : Residue.Value P Q 10 N 18 0)
    (hN : 76 ≤ N) : False := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 3 1)
    (by decide)
  obtain ⟨J,hn,hj⟩ := h'.equation
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  have he := t.end_eqn hj (d := 1) rfl (by decide) (by decide)
  obtain ⟨R,hd,hr,hdiv⟩ := (hv.shifts (by decide) path).leading (by decide)
    t.ap t.bp t.first t.second (by decide) (by omega) ha
  have hs : R.natDegree ≤ 8 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases eq_or_lt_of_le (show 9 ≤ i by omega) with rfl|hl
    · exact hr.trans (zero_mul _)
    exact (degree_lt_iff_coeff_zero R 10).mp hd i hl
  apply NinetyNine.Eight.no_short_bound (m := 5) (l := 3) (by decide) (by decide)
    (by decide) ha hb hn _ hs hdiv
  norm_num at he
  rw [mul_right_comm 3] at he
  exact he

end J2.TwoSixteen
