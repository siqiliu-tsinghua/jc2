module

public import J2.Trace.Arc

/-! # Evaluation on the horizontal axis -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K]

def constantSlice : Plane K →+* Polynomial K where
  toFun P := slice P 0
  map_one' := by simpa using slice_along (1:Polynomial K) 0
  map_zero' := slice_zero _
  map_add' _ _ := slice_add ..
  map_mul' P Q := by simp [slice_mul]

@[simp] theorem constantSlice_x : constantSlice (x K) = Polynomial.X := by
  change slice (x K) 0 = _
  simpa using slice_along (Polynomial.X : Polynomial K) 0

@[simp] theorem constantSlice_y : constantSlice (y K) = 0 := by
  change slice (y K) 0 = _
  simpa using slice_y_pow (K := K) 1 0

@[simp] theorem constantSlice_C (u : K) : constantSlice (C u) = Polynomial.C u := by
  change slice (C u) 0 = _
  simpa using slice_along (Polynomial.C u) 0

@[simp] theorem constantSlice_along (p : Polynomial K) : constantSlice (along p) = p :=
  by change slice (along p) 0 = _; simp [slice_along]

end J2
