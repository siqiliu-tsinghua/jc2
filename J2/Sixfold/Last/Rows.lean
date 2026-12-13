module

public import J2.Sixfold.Last.Shape

/-! # Bilinear equations of the two bounded polynomials -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Last
open Check

def within (e i j : ℕ) : Prop := e*3 ≤ i+3*j ∧ i+2*j ≤ e*4

instance (e i j : ℕ) : Decidable (within e i j) := by unfold within; infer_instance

def pt : Table := fun i j => if within 2 i j then (label (16*j+i),1) else (0,0)
def qt : Table := fun i j => if within 3 i j then (label (128+16*j+i),1) else (0,0)
def row := localRow 8 12 pt qt
def system : System := fun i j => if silent i j then row i j else []

variable {K : Type*} [Field K] {P Q : Plane K} {e i j : ℕ} {σ : ℕ → K}

structure Laws (σ : ℕ → K) : Prop where
  solution : Solution σ system
  first : rowValue σ (row 6 3) ≠ 0
  last : rowValue σ (row 17 1) ≠ 0

def vector (P Q : Plane K) (k : ℕ) :=
  entry (if k < 128 then P else Q) (k%16) (k%128/16)

def values (P Q : Plane K) (k : ℕ) := vector P Q (decode k)

theorem left {i j : ℕ} (hi : i < 16) (hj : j < 8) :
    value (values P Q) (label (16*j+i)) = entry P i j := by
  unfold values
  rw [value_label (vector P Q) (by omega),vector,ite_eq_left (by omega),
    show (16*j+i)%16 = i by omega,show (16*j+i)%128/16 = j by omega]

theorem right {i j : ℕ} (hi : i < 16) (hj : j < 8) :
    value (values P Q) (label (128+16*j+i)) = entry Q i j := by
  unfold values
  rw [value_label (vector P Q) (by omega),vector,ite_eq_right (by omega),
    show (128+16*j+i)%16 = i by omega,show (128+16*j+i)%128/16 = j by omega]

theorem Shape.outside (h : Shape P e) (hn : ¬ within e i j) : entry P i j = 0 := by
  by_contra he
  have h₁ := h.high _ (MvPolynomial.mem_support_iff.mpr he)
  have h₂ := h.low _ (MvPolynomial.mem_support_iff.mpr he)
  rw [wt_dir,idx_left,idx_right] at h₁
  rw [wt_inward,idx_left,idx_right] at h₂
  unfold within at hn
  omega

theorem Pair.laws (h : Pair P Q) : Laws (values P Q) := by
  have hp : Represents (values P Q) pt P := by
    intro i j
    unfold pt
    split
    · rename_i hh
      unfold within at hh
      simp only [Int.cast_one,one_mul]
      exact Last.left (by omega) (by omega)
    · rename_i hh
      rw [h.left.outside hh]
      simp
  have hq : Represents (values P Q) qt Q := by
    intro i j
    unfold qt
    split
    · rename_i hh
      unfold within at hh
      simp only [Int.cast_one,one_mul]
      exact Last.right (by omega) (by omega)
    · rename_i hh
      rw [h.right.outside hh]
      simp
  have hs (i j : ℕ) : rowValue (values P Q) (row i j) = entry (det P Q) i j :=
    local_row hp hq 8 12 i j
  refine ⟨fun i j => ?_,by rw [hs]; exact h.first,by rw [hs]; exact h.last⟩
  unfold system
  split
  · rename_i hh
    rw [hs,h.zero i j hh]
  · rfl

end J2.Sixfold.Last
