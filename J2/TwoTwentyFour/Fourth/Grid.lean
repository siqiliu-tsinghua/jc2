module

public import J2.TwoTwentyFour.Fourth.Source
public import J2.OneNinetySix.Rows

/-! # The coefficient table of the degree-five source -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Fourth
open MvPolynomial Check

variable {K : Type*} [Field K] {P Q : Plane K} {e : ℕ} {J t A B D E : K}

def mJ := label 300
def mt := label 301
def mA := label 302
def mB := label 303
def mD := label 304
def mE := label 305

def slot (e i j : ℕ) := label ((if e = 4 then 0 else 100)+10*i+j)

def grid (e : ℕ) : Check.Table := fun i j =>
  if e+j < 2*i ∨ e+2*i < 3*j then (0,0) else (slot e i j,1)

def coords (P Q : Plane K) (J t A B D E : K) (k : ℕ) : K :=
  if k = 300 then J else if k = 301 then t else if k = 302 then A else
    if k = 303 then B else if k = 304 then D else if k = 305 then E else
    if k = 400 then entry P 1 2*entry P 2 1-2*entry P 0 1 else
    if k = 401 then entry P 1 2*entry P 3 3-4*entry P 0 1 else
    entry (if k < 100 then P else Q) (k%100/10) (k%10)

def inputs (P Q : Plane K) (J t A B D E : K) (k : ℕ) := coords P Q J t A B D E (decode k)

theorem readJ (P Q : Plane K) (J t A B D E : K) :
    value (inputs P Q J t A B D E) mJ = J := by
  unfold inputs mJ
  rw [value_label _ (by decide)]
  rfl

theorem readt (P Q : Plane K) (J t A B D E : K) :
    value (inputs P Q J t A B D E) mt = t := by
  unfold inputs mt
  rw [value_label _ (by decide)]
  rfl

theorem readA (P Q : Plane K) (J t A B D E : K) :
    value (inputs P Q J t A B D E) mA = A := by
  unfold inputs mA
  rw [value_label _ (by decide)]
  rfl

theorem readB (P Q : Plane K) (J t A B D E : K) :
    value (inputs P Q J t A B D E) mB = B := by
  unfold inputs mB
  rw [value_label _ (by decide)]
  rfl

theorem readD (P Q : Plane K) (J t A B D E : K) :
    value (inputs P Q J t A B D E) mD = D := by
  unfold inputs mD
  rw [value_label _ (by decide)]
  rfl

theorem readE (P Q : Plane K) (J t A B D E : K) :
    value (inputs P Q J t A B D E) mE = E := by
  unfold inputs mE
  rw [value_label _ (by decide)]
  rfl

def b₀ := label 400
def s₀ := label 401

theorem readb (P Q : Plane K) (J t A B D E : K) :
    value (inputs P Q J t A B D E) b₀ = entry P 1 2*entry P 2 1-2*entry P 0 1 := by
  unfold inputs b₀
  rw [value_label _ (by decide)]
  rfl

theorem reads₀ (P Q : Plane K) (J t A B D E : K) :
    value (inputs P Q J t A B D E) s₀ = entry P 1 2*entry P 3 3-4*entry P 0 1 := by
  unfold inputs s₀
  rw [value_label _ (by decide)]
  rfl

theorem readP (P Q : Plane K) (J t A B D E : K) {i j : ℕ} (hi : i < 10) (hj : j < 10) :
    value (inputs P Q J t A B D E) (slot 4 i j) = entry P i j := by
  unfold inputs slot
  norm_num
  rw [value_label _ (by omega)]
  unfold coords
  split_ifs <;> first | omega | congr 1 <;> omega

theorem readQ (P Q : Plane K) (J t A B D E : K) {i j : ℕ} (hi : i < 10) (hj : j < 10) :
    value (inputs P Q J t A B D E) (slot 7 i j) = entry Q i j := by
  unfold inputs slot
  norm_num
  rw [value_label _ (by omega)]
  unfold coords
  split_ifs <;> first | omega | congr 1 <;> omega

theorem Model.grids (g : Model P Q J t A B D E) :
    Represents (inputs P Q J t A B D E) (grid 4) P ∧
      Represents (inputs P Q J t A B D E) (grid 7) Q := by
  constructor
  · intro i j
    unfold grid
    split
    · rename_i h
      simp [g.left.off h]
    simpa only [Int.cast_one,one_mul] using readP P Q J t A B D E (i := i) (j := j)
      (by omega) (by omega)
  · intro i j
    unfold grid
    split
    · rename_i h
      simp [g.right.off h]
    simpa only [Int.cast_one,one_mul] using readQ P Q J t A B D E (i := i) (j := j)
      (by omega) (by omega)

open OneNinetySix (sourceTerm row_append source_read)

def partJ : System := fun i j =>
    sourceTerm 1 mJ 1 6 1 i j ++
    sourceTerm (-4) mJ mt 5 1 i j ++
    sourceTerm (-4) mJ 1 5 2 i j ++
    sourceTerm 6 mJ (mt*mt) 4 1 i j ++
    sourceTerm 12 mJ mt 4 2 i j ++
    sourceTerm 6 mJ 1 4 3 i j ++
    sourceTerm (-4) mJ (mt*mt*mt) 3 1 i j ++
    sourceTerm (-12) mJ (mt*mt) 3 2 i j ++
    sourceTerm (-12) mJ mt 3 3 i j ++
    sourceTerm (-4) mJ 1 3 4 i j ++
    sourceTerm 1 mJ (mt*mt*mt*mt) 2 1 i j ++
    sourceTerm 4 mJ (mt*mt*mt) 2 2 i j ++
    sourceTerm 6 mJ (mt*mt) 2 3 i j ++
    sourceTerm 4 mJ mt 2 4 i j ++
    sourceTerm 1 mJ 1 2 5 i j

theorem partJ_eq (P Q : Plane K) (J t A B D E : K) (i j : ℕ) :
    rowValue (inputs P Q J t A B D E) (partJ i j) =
      entry (x K*y K*(C J*x K*(x K-y K-C t)^4)) i j := by
  simp only [partJ,row_append,source_read,value_one,value_mul,readJ,readt,
    ← entry_add]
  apply congrArg (fun p => entry p i j)
  simp only [map_mul,map_one,map_intCast]
  ring

def partA : System := fun i j =>
    sourceTerm 1 mA 1 4 1 i j ++
    sourceTerm (-3) mA mt 3 1 i j ++
    sourceTerm (-3) mA 1 3 2 i j ++
    sourceTerm 3 mA (mt*mt) 2 1 i j ++
    sourceTerm 6 mA mt 2 2 i j ++
    sourceTerm 3 mA 1 2 3 i j ++
    sourceTerm (-1) mA (mt*mt*mt) 1 1 i j ++
    sourceTerm (-3) mA (mt*mt) 1 2 i j ++
    sourceTerm (-3) mA mt 1 3 i j ++
    sourceTerm (-1) mA 1 1 4 i j

theorem partA_eq (P Q : Plane K) (J t A B D E : K) (i j : ℕ) :
    rowValue (inputs P Q J t A B D E) (partA i j) =
      entry (x K*y K*(C A*(x K-y K-C t)^3)) i j := by
  simp only [partA,row_append,source_read,value_one,value_mul,readA,readt,
    ← entry_add]
  apply congrArg (fun p => entry p i j)
  simp only [map_mul,map_one,map_intCast]
  ring

def partB : System := fun i j =>
    sourceTerm 1 mB 1 3 1 i j ++
    sourceTerm (-2) mB mt 2 1 i j ++
    sourceTerm (-2) mB 1 2 2 i j ++
    sourceTerm 1 mB (mt*mt) 1 1 i j ++
    sourceTerm 2 mB mt 1 2 i j ++
    sourceTerm 1 mB 1 1 3 i j

theorem partB_eq (P Q : Plane K) (J t A B D E : K) (i j : ℕ) :
    rowValue (inputs P Q J t A B D E) (partB i j) =
      entry (x K*y K*(C B*(x K-y K-C t)^2)) i j := by
  simp only [partB,row_append,source_read,value_one,value_mul,readB,readt,
    ← entry_add]
  apply congrArg (fun p => entry p i j)
  simp only [map_mul,map_one,map_intCast]
  ring

def partD : System := fun i j =>
    sourceTerm 1 mD 1 2 1 i j ++
    sourceTerm (-1) mD mt 1 1 i j ++
    sourceTerm (-1) mD 1 1 2 i j

theorem partD_eq (P Q : Plane K) (J t A B D E : K) (i j : ℕ) :
    rowValue (inputs P Q J t A B D E) (partD i j) =
      entry (x K*y K*(C D*(x K-y K-C t)^1)) i j := by
  simp only [partD,row_append,source_read,value_one,readD,readt,
    ← entry_add]
  apply congrArg (fun p => entry p i j)
  simp only [map_mul,map_one,map_intCast]
  ring

def partE : System := fun i j =>
    sourceTerm 1 mE 1 1 1 i j

theorem partE_eq (P Q : Plane K) (J t A B D E : K) (i j : ℕ) :
    rowValue (inputs P Q J t A B D E) (partE i j) =
      entry (x K*y K*(C E)) i j := by
  simp only [partE,source_read,value_one,readE]
  apply congrArg (fun p => entry p i j)
  simp only [map_mul,map_one,map_intCast]
  ring

def rows : System := fun i j =>
  bracket (grid 4) (grid 7) i j ++ (partJ i j ++ partA i j ++ partB i j ++ partD i j ++ partE i j)

theorem Model.rows_eq (g : Model P Q J t A B D E) :
    Solution (inputs P Q J t A B D E) rows := by
  intro i j
  rw [rows,row_append,row_bracket g.grids.1 g.grids.2,g.equation,neg_add_eq_zero]
  simp only [row_append,partJ_eq,partA_eq,partB_eq,partD_eq,partE_eq,← entry_add,rhs,mul_add,pow_one]

theorem Model.pivot [CharZero K] (g : Model P Q J t A B D E) : entry P 3 2 ≠ 0 := by
  have h₁ := g.rows_eq 10 9
  have h₂ := g.rows_eq 8 5
  have h₃ := g.rows_eq 6 1
  rw [show rows 10 9 = [(slot 4 3 2,slot 7 7 7,-7),(slot 4 4 4,slot 7 6 5,4)] by
    decide +kernel] at h₁
  rw [show rows 8 5 = [(slot 4 2 0,slot 7 6 5,-10),(slot 4 3 2,slot 7 5 3,1),
    (slot 4 4 4,slot 7 4 1,12)] by decide +kernel] at h₂
  rw [show rows 6 1 = [(slot 4 2 0,slot 7 4 1,-2),(mJ,1,1)] by decide +kernel] at h₃
  intro hz
  norm_num [rowValue,readP,readQ,readJ,value_one,hz,g.left.edge] at h₁
  norm_num [rowValue,readP,readQ,readJ,value_one,hz,g.left.edge,h₁] at h₂
  norm_num [rowValue,readP,readQ,readJ,value_one,h₂,g.jn] at h₃

end J2.TwoTwentyFour.Fourth
