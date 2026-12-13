module

public import J2.TwoTwentyFour.First.Input
public import J2.OneNinetySix.Rows

/-! # Encoding the two degree triangles and the source -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.First
open Check MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {c d t D E J : K}
  {σ : ℕ → K} {e : ℕ} {o : Bool}

def B := label 300
def A := label 301
def T := label 302
def H := label 303
def W := label 304
def L := label 305

def slot (e i j : ℕ) := label ((if e = 3 then 0 else 100)+10*i+j)

def grid (o : Bool) (e : ℕ) : Check.Table := fun i j =>
  if i+j > e ∨ (i = 0 ∧ 4*j < e) then (0,0)
  else if i = 0 ∧ j = e then (1,1)
  else if i = 0 ∧ e = 3 ∧ j = 2 then (1,if o then 1 else 0)
  else if i = 0 ∧ e = 3 ∧ j = 1 ∧ o = false then (1,1)
  else (slot e i j,1)

def coords (P Q : Plane K) (c d t D E J : K) (k : ℕ) : K :=
  if k = 300 then d else if k = 301 then c else if k = 302 then -t else
    if k = 303 then J*D else if k = 304 then J*E else if k = 305 then J else
    entry (if k < 100 then P else Q) (k%100/10) (k%10)

def inputs (P Q : Plane K) (c d t D E J : K) (k : ℕ) := coords P Q c d t D E J (decode k)

theorem readB (P Q : Plane K) (c d t D E J : K) :
    value (inputs P Q c d t D E J) B = d := by
  unfold inputs B
  rw [value_label _ (by decide)]
  rfl

theorem readA (P Q : Plane K) (c d t D E J : K) :
    value (inputs P Q c d t D E J) A = c := by
  unfold inputs A
  rw [value_label _ (by decide)]
  rfl

theorem readT (P Q : Plane K) (c d t D E J : K) :
    value (inputs P Q c d t D E J) T = -t := by
  unfold inputs T
  rw [value_label _ (by decide)]
  rfl

theorem readH (P Q : Plane K) (c d t D E J : K) :
    value (inputs P Q c d t D E J) H = J*D := by
  unfold inputs H
  rw [value_label _ (by decide)]
  rfl

theorem readW (P Q : Plane K) (c d t D E J : K) :
    value (inputs P Q c d t D E J) W = J*E := by
  unfold inputs W
  rw [value_label _ (by decide)]
  rfl

theorem readL (P Q : Plane K) (c d t D E J : K) :
    value (inputs P Q c d t D E J) L = J := by
  unfold inputs L
  rw [value_label _ (by decide)]
  rfl

theorem grid_read (g : OneNinetySix.Shape P e c d) (hh : entry P 0 e = 1)
    (ht : e = 3 → entry P 0 2 = if o then 1 else 0)
    (hs : e = 3 → o = false → entry P 0 1 = 1)
    (hc : ∀ i j, i+j ≤ e → value σ (slot e i j) = entry P i j) :
    Represents σ (grid o e) P := by
  intro i j
  unfold grid
  split
  · rename_i he
    rcases he with he|⟨rfl,he⟩
    · simp [g.off he]
    simp [g.bottom he]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    simp [value_one,hh]
  split
  · rename_i h
    obtain ⟨rfl,rfl,rfl⟩ := h
    cases o <;> simp [value_one,ht rfl]
  split
  · rename_i h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simp [value_one,hs rfl rfl]
  simpa only [Int.cast_one,one_mul] using hc i j (by omega)

theorem Setup.grids (g : Setup P Q c d t D E J o) :
    Represents (inputs P Q c d t D E J) (grid o 3) P ∧
      Represents (inputs P Q c d t D E J) (grid o 8) Q := by
  constructor
  · refine grid_read g.left g.p (fun _ => g.second) (fun _ => g.small) ?_
    intro i j h
    unfold inputs slot
    norm_num
    rw [value_label _ (by omega)]
    unfold coords
    split_ifs <;> first | omega | congr 1 <;> omega
  · refine grid_read g.right g.q (by omega) (by omega) ?_
    intro i j h
    unfold inputs slot
    norm_num
    rw [value_label _ (by omega)]
    unfold coords
    split_ifs <;> first | omega | congr 1 <;> omega

open OneNinetySix (sourceTerm row_append source_read drift)

def bracketRows (o : Bool) : System := fun i j =>
  localRow 3 8 (grid o 3) (grid o 8) i j ++
    sourceTerm (-1) L 1 0 3 i j ++
    sourceTerm (-2) L B 2 2 i j ++ sourceTerm (-2) L A 3 2 i j ++
    sourceTerm (-2) L T 4 2 i j ++ sourceTerm (-1) L (B*B) 4 1 i j ++
    sourceTerm (-2) L (A*B) 5 1 i j ++ sourceTerm (-2) L (T*B) 6 1 i j ++
    sourceTerm (-1) L (A*A) 6 1 i j ++ sourceTerm (-2) L (A*T) 7 1 i j ++
    sourceTerm (-1) L (T*T) 8 1 i j ++ sourceTerm (-1) 1 H 8 1 i j ++
    sourceTerm (-1) 1 W 9 1 i j

/-- The last option allows the verifier to substitute a product as a whole
or expand its factors individually. -/
def system (o : Bool) : System := fun i j =>
  if j = 16 ∧ i < 3 then shearRow 3 (grid o 3) A B 3 2 i 0
  else if 32 ≤ j ∧ i + 4*(j-32) < 8 then shearRow 8 (grid o 8) A B 3 2 i (j-32)
  else if 40 ≤ j then [(i*j,1,1),(i,j,-1)]
  else bracketRows o i j

theorem Setup.bracket (g : Setup P Q c d t D E J o) :
    Solution (inputs P Q c d t D E J) (bracketRows o) := by
  intro i j
  simp only [bracketRows,row_append,source_read,local_row g.grids.1 g.grids.2,g.source,
    value_one,value_mul,readA,readB,readT,readH,readW,readL,← entry_add]
  suffices he : ∀ a : Plane K, a = 0 → entry a i j = 0 from by
    apply he
    simp only [drift,map_mul,map_one,map_neg,map_intCast]
    ring
  rintro _ rfl
  simp [entry]

theorem Setup.solution (g : Setup P Q c d t D E J o) :
    Solution (inputs P Q c d t D E J) (system o) := by
  intro i j
  unfold system
  split
  · rw [shear_row g.grids.1 g.left.degree,readA,readB]
    exact g.left.regular (by omega)
  split
  · rw [shear_row g.grids.2 g.right.degree,readA,readB]
    exact g.right.regular (by omega)
  split
  · simp [rowValue,value_mul,value_one]
  exact g.bracket i j

end J2.TwoTwentyFour.First
