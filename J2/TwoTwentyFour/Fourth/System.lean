module

public import J2.TwoTwentyFour.Fourth.Grid
public import J2.TwoTwentyFour.Fourth.Scale
public import J2.Check.Relation

/-! # The normalized equations and monomial splitting identities -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Fourth
open Check

variable {K : Type*} [Field K] {P Q : Plane K} {e : ℕ} {J t A B D E : K}

def system : System := fun i j =>
  if j = 20 then [(slot 4 4 4,1,1),(1,1,-1)]
  else if j = 21 then [(slot 7 7 7,1,1),(1,1,-1)]
  else if j = 22 then [(slot 4 3 2,1,1),(1,1,-1)]
  else if j = 23 then [(slot 7 4 4,1,1)]
  else if j = 24 then [(b₀,1,1),(slot 4 1 2,slot 4 2 1,-1),(slot 4 0 1,1,2)]
  else if j = 25 then [(s₀,1,1),(slot 4 1 2,slot 4 3 3,-1),(slot 4 0 1,1,4)]
  else if 40 ≤ j then [(i*j,1,1),(i,j,-1)]
  else rows i j

theorem Normal.solution (h : Normal P Q J t A B D E) :
    Solution (inputs P Q J t A B D E) system := by
  intro i j
  unfold system
  split_ifs
  · norm_num [rowValue,readP,h.p,value_one]
  · norm_num [rowValue,readQ,h.q,value_one]
  · norm_num [rowValue,readP,h.a,value_one]
  · norm_num [rowValue,readQ,h.z,value_one]
  · norm_num [rowValue,readP,readb,value_one]
  · norm_num [rowValue,readP,reads₀,value_one]
  · simp [rowValue,value_one,value_mul]
  exact h.rows_eq i j

theorem Model.solution [CharZero K] [IsAlgClosed K] (h : Model P Q J t A B D E) :
    ∃ σ : ℕ → K, Solution σ system := by
  obtain ⟨U,V,j,s,a,b,d,e,h'⟩ := h.normalize h.pivot
  exact ⟨_,h'.solution⟩

/-- Discard expansions containing a parameter once a new formula for it is available. -/
def retain (xs : List ℕ) (db : Book) := db.filter (fun f => !xs.contains f.1)

theorem retained {σ : ℕ → K} {db : Book} (h : Holds σ db) (xs : List ℕ) :
    Holds σ (retain xs db) := fun f hf => h f (List.mem_filter.mp hf).1

end J2.TwoTwentyFour.Fourth
