module

public import J2.TwoTwentyEight.Specialize

/-! # The cubic coefficient from the first linear elimination -/

@[expose] public section
noncomputable section
namespace J2.MovingSeven
open Polynomial TwoTwentyEight TwoTwentyEight.Candidate Check

variable {K : Type*} [Field K] {σ : ℕ → K} {s : Series} {f : Polynomial K}

def reversed (n : ℕ) (s : Series) : Series := fun j => s (revAt n j)

theorem reversed_ok (h : ModelsCoeffs σ s f) (n : ℕ) :
    ModelsCoeffs σ (reversed n s) (reflect n f) := by
  intro j
  rw [reversed,h,coeff_reflect]

def reciprocal (s : Series) : Series :=
  let t := Series.diff (.const 1) s
  let q := Series.prod t t
  let r := Series.prod q t
  let w := Series.prod r t
  Series.plus (.plus (.plus (.plus (.const 1) (.scalar 3 t))
    (.scalar 6 q)) (.scalar 10 r)) (.scalar 15 w)

theorem reciprocal_ok (h : ModelsCoeffs σ s f) :
    ModelsCoeffs σ (reciprocal s) (inverseCube f) := by
  have H := ModelsCoeffs.const σ 1
  have T := H.diff h
  have S := T.prod T
  have R := S.prod T
  have W := R.prod T
  simpa [reciprocal,inverseCube,pow_succ,map_ofNat] using
    (((H.plus (T.scalar 3)).plus (S.scalar 6)).plus (R.scalar 10)).plus (W.scalar 15)

/-- Expand only the fourth coefficient after solving the first linear system. -/
def cubicRow : Check.Sum :=
  let δ := reversed 7 (solvedD true)
  let w := reversed 6 (Series.prod (.prod axisPoly axisPoly) modelPoly)
  Series.prod (.prod (.prod δ δ) δ) (reciprocal w) 4

variable [CharP K 5189] (c : Candidate K true)

theorem cubicRow_ok : Check.eval c.assign cubicRow = 0 := by
  have T := reversed_ok c.solvedD_ok 7
  have A := axis_ok c.assign
  have W := reversed_ok ((A.prod A).prod (model_ok c.assign)) 6
  have h := (((T.prod T).prod T).prod (reciprocal_ok W)) 4
  apply h.trans
  rw [← sq,← pow_succ,← sq]
  exact c.data.cases.2.2

end J2.MovingSeven
