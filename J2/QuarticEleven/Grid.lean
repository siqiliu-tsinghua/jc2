module

public import J2.QuarticEleven.Normalize
public import J2.OneNinetySix.Rows

/-! # The two coefficient triangles and the inverse shear rows -/

@[expose] public section
noncomputable section
namespace J2.QuarticEleven
open Check MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {c d t D E J : K}
  {σ : ℕ → K} {e : ℕ}

def B := label 300
def A := label 301
def T := label 302
def H := label 303
def W := label 304
def L := label 305

def slot (e i j : ℕ) := label ((if e = 4 then 0 else 144)+12*i+j)

def grid (e : ℕ) : Check.Table := fun i j =>
  if i+j > e ∨ 3*i+j < e then (0,0)
  else if i = 0 ∧ j = e then (1,1)
  else if e = 4 ∧ i = 1 ∧ j = 1 then (1,1)
  else (slot e i j,1)

def coords (P Q : Plane K) (c d t D E J : K) (k : ℕ) : K :=
  if k = 300 then d else if k = 301 then c else if k = 302 then -t else
    if k = 303 then J*D else if k = 304 then J*E else if k = 305 then J else
    entry (if k < 144 then P else Q) (k%144/12) (k%12)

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
    (hb : Bound (inward 1 3) P (-(e:ℤ))) (hs : e = 4 → entry P 1 1 = 1)
    (hc : ∀ i j, i+j ≤ e → value σ (slot e i j) = entry P i j) :
    Represents σ (grid e) P := by
  intro i j
  unfold grid
  split
  · rename_i he
    rcases he with he|he
    · simp [g.off he]
    simp [show entry P i j = 0 from by_contra (fun hn => he.not_ge (lower hb hn))]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    simp [value_one,hh]
  split
  · rename_i h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [value_one,hs rfl]
  simpa only [Int.cast_one,one_mul] using hc i j (by omega)

theorem Setup.grids (g : Setup P Q c d t D E J) :
    Represents (inputs P Q c d t D E J) (grid 4) P ∧
      Represents (inputs P Q c d t D E J) (grid 11) Q := by
  constructor
  · refine grid_read g.left g.p g.lp (fun _ => g.small) ?_
    intro i j h
    unfold inputs slot
    norm_num
    rw [value_label _ (by omega)]
    unfold coords
    split_ifs <;> first | omega | congr 1 <;> omega
  · refine grid_read g.right g.q g.lq (by omega) ?_
    intro i j h
    unfold inputs slot
    norm_num
    rw [value_label _ (by omega)]
    unfold coords
    split_ifs <;> first | omega | congr 1 <;> omega

open OneNinetySix (sourceTerm row_append source_read drift)

def bracketRows : System := fun i j =>
  localRow 4 11 (grid 4) (grid 11) i j ++
    sourceTerm (-1) L 1 4 3 i j ++
    sourceTerm (-2) L B 6 2 i j ++ sourceTerm (-2) L A 7 2 i j ++
    sourceTerm (-2) L T 8 2 i j ++ sourceTerm (-1) L (B*B) 8 1 i j ++
    sourceTerm (-2) L (A*B) 9 1 i j ++ sourceTerm (-2) L (T*B) 10 1 i j ++
    sourceTerm (-1) L (A*A) 10 1 i j ++ sourceTerm (-2) L (A*T) 11 1 i j ++
    sourceTerm (-1) L (T*T) 12 1 i j ++ sourceTerm (-1) 1 H 12 1 i j ++
    sourceTerm (-1) 1 W 13 1 i j

def system : System := fun i j =>
  if j = 16 ∧ i < 4 then shearRow 4 (grid 4) A B 3 2 i 0
  else if 44 ≤ j ∧ i + 4*(j-44) < 11 then shearRow 11 (grid 11) A B 3 2 i (j-44)
  else bracketRows i j

theorem Setup.bracket (g : Setup P Q c d t D E J) :
    Solution (inputs P Q c d t D E J) bracketRows := by
  intro i j
  simp only [bracketRows,row_append,source_read,local_row g.grids.1 g.grids.2,g.source,
    value_one,value_mul,readA,readB,readT,readH,readW,readL,← entry_add]
  suffices he : ∀ a : Plane K, a = 0 → entry a i j = 0 from by
    apply he
    simp only [drift,map_mul,map_one,map_neg,map_intCast]
    ring
  rintro _ rfl
  simp [entry]

theorem Setup.solution (g : Setup P Q c d t D E J) :
    Solution (inputs P Q c d t D E J) system := by
  intro i j
  unfold system
  split
  · rw [shear_row g.grids.1 g.left.degree,readA,readB]
    exact g.left.regular (by omega)
  split
  · rw [shear_row g.grids.2 g.right.degree,readA,readB]
    exact g.right.regular (by omega)
  exact g.bracket i j

end J2.QuarticEleven
