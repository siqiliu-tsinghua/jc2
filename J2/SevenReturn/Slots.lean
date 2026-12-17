module

public import J2.SevenReturn.Reduced

/-! # Coefficient labels for the quartic and its two errors -/

@[expose] public section
noncomputable section
namespace J2.SevenReturn
open Check

variable {K : Type*} [Field K] {P Q S T V U R W : Plane K} {J L N a b c d t : K}
    {m n e k i j : ℕ} {f g : Polynomial K}

def tag (e i j : ℕ) := label (8+25*(e-1)+5*i+j)

def inside (e i j : ℕ) : Bool :=
  i+4*j ≤ 4*(5-e) && i ≤ j+e

def table (e : ℕ) : Table := fun i j =>
  if e = 1 ∧ i = 0 ∧ j = 4 then (1,1) else
  if e = 1 ∧ i = 4 ∧ j = 3 then (1,-1) else
  if inside e i j then (tag e i j,1) else (1,0)

def input (V R U : Plane K) (J L N a b c : K) (n : ℕ) :=
  if n = 0 then N else if n = 1 then a else if n = 2 then b else if n = 3 then c else
  if n = 6 then J else if n = 7 then L else
    entry (if n < 33 then V else if n < 58 then R else U) ((n-8)%25/5) ((n-8)%5)

def assignment (V R U : Plane K) (J L N a b c : K) :=
  fun i => input V R U J L N a b c (decode i)

variable (V R U J L N a b c)

theorem at_input (hi : i < 512) :
    value (assignment V R U J L N a b c) (label i) = input V R U J L N a b c i :=
  value_label _ hi

theorem at_tag (he : e = 1 ∨ e = 2 ∨ e = 3) (hi : i ≤ 4) (hj : j ≤ 4) :
    value (assignment V R U J L N a b c) (tag e i j) =
      entry (if e = 1 then V else if e = 2 then R else U) i j := by
  rw [tag,at_input _ _ _ _ _ _ _ _ _ (by omega),input]
  rcases he with rfl|rfl|rfl
  all_goals
    simp (disch := omega) only [ite_eq_left,ite_eq_right]
    congr 1 <;> omega

variable {V R U J L N a b c}

theorem outside (h : Band e P) (hw : ¬inside e i j) : entry P i j = 0 := by
  by_contra hh
  have hv := MvPolynomial.mem_support_iff.mpr hh
  have hs := h.right _ hv
  have hu := h.upper _ hv
  rw [wt_dir,idx_left,idx_right] at hs hu
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at hw
  omega

theorem Quartic.represents (h : Quartic V R U J L N a b c) (he : e = 1 ∨ e = 2 ∨ e = 3) :
    Represents (assignment V R U J L N a b c) (table e)
      (if e = 1 then V else if e = 2 then R else U) := by
  have hw : Band e (if e = 1 then V else if e = 2 then R else U) := by
    rcases he with rfl|rfl|rfl
    · exact h.v
    · exact h.r
    · exact h.u
  intro i j
  rw [table]
  split
  · next hh =>
      obtain ⟨rfl,rfl,rfl⟩ := hh
      simp [h.first,value_one]
  split
  · next hh =>
      obtain ⟨rfl,rfl,rfl⟩ := hh
      simp [h.second,value_one]
  split
  · next hi =>
      simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at hi
      simp only [Int.cast_one,one_mul]
      exact at_tag _ _ _ _ _ _ _ _ _ he (by omega) (by omega)
  next hi => simp [outside hw hi]

end J2.SevenReturn
