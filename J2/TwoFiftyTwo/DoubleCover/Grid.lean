module

public import J2.TwoFiftyTwo.DoubleCover.Regular
public import J2.TwoFiftyTwo.DoubleCover.Normalize
public import J2.TwoFiftyTwo.DoubleCover.Equation
public import J2.Check.Labels
public import J2.Check.Local
public import J2.Check.Relation

/-! # Sparse labels for the three reduced polynomial tables -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open Check

variable {K : Type*} [Field K] {H N T : Plane K} {c d t D E J : K}

def slot (k i j : ℕ) := label (k*36+i*6+j)

def jacobian := label 108
def shift₂ := label 109
def shift₃ := label 110
def shift₄ := label 111
def end₈ := label 112
def end₉ := label 113

def grid (k : ℕ) : Table := fun i j =>
  if 3+k < i+j then (0,0)
  else if k = 0 ∧ i = 0 ∧ j = 3 then (1,1)
  else if (k ≤ 1 ∧ i ≤ 1 ∧ j = 0) ∨
      (k = 1 ∧ ((i ≤ 1 ∧ 3 ≤ j) ∨ i = 4)) then (0,0)
  else (slot k i j,1)

def read (H N T : Plane K) (J d c t D E : K) (s : ℕ) : K :=
  if s < 108 then
    entry (if s < 36 then H else if s < 72 then N else T) (s%36/6) (s%6)
  else if s = 108 then J else if s = 109 then d else if s = 110 then c
  else if s = 111 then -t else if s = 112 then D else E

def inputs (H N T : Plane K) (J d c t D E : K) (s : ℕ) :=
  read H N T J d c t D E (decode s)

theorem read_slot {k i j : ℕ} (hk : k ≤ 2) (hi : i ≤ 5) (hj : j ≤ 5) :
    value (inputs H N T J d c t D E) (slot k i j) =
      entry (if k = 0 then H else if k = 1 then N else T) i j := by
  unfold slot inputs
  rw [value_label _ (by omega)]
  unfold read
  split_ifs <;> first | omega | congr 1 <;> omega

theorem Frame.grids (g : Frame H N T c d t D E J) {k : ℕ} (hk : k ≤ 2) :
    Represents (inputs H N T J d c t D E) (grid k)
      (if k = 0 then H else if k = 1 then N else T) := by
  intro i j
  unfold grid
  split
  · rename_i hi
    simp only [Int.cast_zero,zero_mul]
    symm
    split_ifs
    · exact entry_zero (k := 3) g.h.bound (by omega)
    · exact entry_zero (k := 4) g.n.bound (by omega)
    · exact entry_zero (k := 5) g.bound (by omega)
  split
  · rename_i ht
    obtain ⟨rfl,rfl,rfl⟩ := ht
    simp [value_one,g.h.unit]
  split
  · rename_i ht
    simp only [Int.cast_zero,zero_mul]
    have hc : (k = 0 ∧ (i = 0 ∨ i = 1) ∧ j = 0) ∨ k = 1 ∧
        ((i = 0 ∧ (j = 0 ∨ j = 3 ∨ j = 4)) ∨ (i = 1 ∧ (j = 0 ∨ j = 3)) ∨
          (i = 4 ∧ j = 0)) := by omega
    rcases hc with ⟨rfl,(rfl|rfl),rfl⟩ |
      ⟨rfl,(⟨rfl,(rfl|rfl|rfl)⟩ | ⟨rfl,(rfl|rfl)⟩ | ⟨rfl,rfl⟩)⟩ <;>
      simp [g.h.zero,g.h.short,g.regular.low,g.regular.next,g.n.n₀₃,g.n.n₀₄,g.n.n₁₃,g.n.n₄₀]
  simpa only [Int.cast_one,one_mul] using
    (read_slot (H := H) (N := N) (T := T) (J := J) (d := d) (c := c) (t := t) (D := D) (E := E)
      hk (i := i) (j := j) (by omega) (by omega))

theorem readH {i j : ℕ} (hi : i ≤ 5) (hj : j ≤ 5) :
    value (inputs H N T J d c t D E) (slot 0 i j) = entry H i j :=
  read_slot (H := H) (N := N) (T := T) (k := 0) (by decide) hi hj

theorem readN {i j : ℕ} (hi : i ≤ 5) (hj : j ≤ 5) :
    value (inputs H N T J d c t D E) (slot 1 i j) = entry N i j :=
  read_slot (H := H) (N := N) (T := T) (k := 1) (by decide) hi hj

theorem readT {i j : ℕ} (hi : i ≤ 5) (hj : j ≤ 5) :
    value (inputs H N T J d c t D E) (slot 2 i j) = entry T i j :=
  read_slot (H := H) (N := N) (T := T) (k := 2) (by decide) hi hj

theorem read_jacobian :
    value (inputs H N T J d c t D E) jacobian = J := by
  unfold inputs jacobian
  rw [value_label _ (by decide)]
  rfl

theorem read_shift₂ :
    value (inputs H N T J d c t D E) shift₂ = d := by
  unfold inputs shift₂
  rw [value_label _ (by decide)]
  rfl

theorem read_shift₃ :
    value (inputs H N T J d c t D E) shift₃ = c := by
  unfold inputs shift₃
  rw [value_label _ (by decide)]
  rfl

theorem read_shift₄ :
    value (inputs H N T J d c t D E) shift₄ = -t := by
  unfold inputs shift₄
  rw [value_label _ (by decide)]
  rfl

theorem read_end₈ :
    value (inputs H N T J d c t D E) end₈ = D := by
  unfold inputs end₈
  rw [value_label _ (by decide)]
  rfl

theorem read_end₉ :
    value (inputs H N T J d c t D E) end₉ = E := by
  unfold inputs end₉
  rw [value_label _ (by decide)]
  rfl

end J2.TwoFiftyTwo.DoubleCover
