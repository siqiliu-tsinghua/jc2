module

public import J2.TallSeventeen.Rows

/-! # The last normalized clock coefficient at height thirty-three is nonzero -/

@[expose] public section
noncomputable section
namespace J2.Seventeen378
open Polynomial
open scoped Classical

open Check TallSeventeen

variable {K : Type*} [Field K] [CharZero K] {D B G : K[X]} {d b g k : ℕ}
    {c : ℤ} {q : Combo}

theorem last_nonzero (h : Reduced d b g D B G) (hd : d ≤ 9) (hn : d+b+g = 10)
    (hs : checks (equations d b g 9) (0,1,[(label 9^k,1)]) c q = true) : False := by
  have he := (h.rows (by omega) 9).check hs
  change Check.eval (fun x => coords d b D B G (decode x)) [(label 9^k,1)] = 0 at he
  rw [Check.eval,Check.eval,Int.cast_one,one_mul,add_zero,Check.value_pow,
    value_label _ (by decide),coords,ite_eq_right (by omega : ¬ 9 < d)] at he
  split at he
  · rw [show 9+1-d = b by omega,← h.db,coeff_natDegree] at he
    have hb : B ≠ 0 := fun hz => one_ne_zero (h.bi.symm.trans (by rw [hz,coeff_zero]))
    exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hb) he
  rw [show 9+1-(d+b) = g by omega,← h.dg,coeff_natDegree] at he
  have hg : G ≠ 0 := fun hz => one_ne_zero (h.gi.symm.trans (by rw [hz,coeff_zero]))
  exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg) he

end J2.Seventeen378
