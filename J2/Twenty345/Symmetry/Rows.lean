module

public import J2.Twenty345.Symmetry.Encode
meta import J2.Twenty345.Symmetry.Encode
import Mathlib.Tactic.Eval

/-! # Checked coefficients of the identity for the three translated factors -/

@[expose] public section
namespace J2.Twenty345.Symmetry.Elim
open Polynomial Check

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
set_option Elab.async false

def inputs : List Check.Sum := eval% ((List.range 14).map fun i => clock (1+i))
def source : Check.Sum := eval% clock 0

private theorem split {indices : List ℕ} {rows : List Check.Sum} (n : ℕ)
    (left : rows.take n = (indices.take n).map (fun i => clock (1+i)))
    (right : rows.drop n = (indices.drop n).map (fun i => clock (1+i))) :
    rows = indices.map (fun i => clock (1+i)) := by
  rw [← List.take_append_drop n indices,List.map_append,← left,← right,List.take_append_drop]

theorem inputs_eq : inputs = (List.range 14).map (fun i => clock (1+i)) := by
  iterate 4
    apply split 3
    · as_aux_lemma => decide +kernel
  as_aux_lemma => decide +kernel

theorem source_eq : source = clock 0 := by
  decide +kernel

theorem constraints {K : Type*} [Field K] {σ : ℕ → K} {J : K}
    (h : ModelsCoeffs σ clock (C J)) :
    Zeroes σ inputs ∧ Check.eval σ source = J := by
  rw [inputs_eq,source_eq,h,coeff_C_zero]
  exact ⟨h.rows (a := 1) (b := 14) (fun i hi _ => by rw [coeff_C,ite_eq_right (by omega)]),rfl⟩

end J2.Twenty345.Symmetry.Elim
