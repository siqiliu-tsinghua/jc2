module

public import J2.TwoFiftyTwo.DoubleCover.Grid
public import J2.OneNinetySix.Rows

/-! # Checked coefficient rows for the cubic differential equation -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open Check MvPolynomial OneNinetySix

variable {K : Type*} [Field K] {P Q H N T : Plane K} {a b c d t D E J k : K} {σ : ℕ → K}

def stretch (n : ℤ) (z : Term) (r : Row) : Row :=
  if z.2 = 0 then [] else r.map fun (a,b,m) => (z.1*a,b,n*z.2*m)

def weightRow (n : ℤ) (p : Check.Table) (F : System) : System := fun i j =>
  (List.range (i+1)).flatMap fun k =>
    (List.range (j+1)).flatMap fun l =>
      stretch n (p k l) (F (i-k) (j-l))

def padRow (F : System) : System := fun i j =>
  if 2 ≤ i then F (i-2) j else []

theorem stretch_value (n : ℤ) (z : Term) (r : Row) :
    rowValue σ (stretch n z r) = n*(z.2*value σ z.1)*rowValue σ r := by
  unfold stretch
  split
  · rename_i h
    simp [h,rowValue]
  induction r with
  | nil => simp [rowValue]
  | cons t ts ih =>
    rcases t with ⟨a,b,m⟩
    simp only [rowValue,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,value_mul,Int.cast_mul,Int.cast_mul]
    ring

theorem weight_value {p : Check.Table} {F : System} (n : ℤ)
    (hp : Represents σ p P) (hf : ∀ i j, rowValue σ (F i j) = entry Q i j) (i j : ℕ) :
    rowValue σ (weightRow n p F i j) = entry (C (n:K)*(P*Q)) i j := by
  unfold Represents at hp
  rw [entry_scale,entry_mul]
  simp only [weightRow,row_range,stretch_value,hp,hf,Finset.mul_sum]
  simp only [mul_assoc]

theorem pad_value {F : System} (hf : ∀ i j, rowValue σ (F i j) = entry Q i j) (i j : ℕ) :
    rowValue σ (padRow F i j) = entry (x K^2*Q) i j := by
  by_cases hi : 2 ≤ i
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hi
    simp [padRow,hf,Residue.entry_pad]
  simp [padRow,hi,entry_x_pow_mul (Nat.lt_of_not_ge hi),rowValue]

def mainRows : System := fun i j =>
  weightRow 2 (grid 0) (localRow 3 5 (grid 0) (grid 2)) i j ++
    padRow (localRow 4 5 (grid 1) (grid 2)) i j ++
    weightRow (-3) (grid 1) (localRow 3 4 (grid 0) (grid 1)) i j ++
    stretch (-2) (jacobian,1) (
      sourceTerm 1 1 1 0 3 i j ++ sourceTerm 2 1 shift₂ 2 2 i j ++
      sourceTerm 2 1 shift₃ 3 2 i j ++ sourceTerm 2 1 shift₄ 4 2 i j ++
      sourceTerm 1 shift₂ shift₂ 4 1 i j ++ sourceTerm 2 shift₃ shift₂ 5 1 i j ++
      sourceTerm 2 shift₄ shift₂ 6 1 i j ++ sourceTerm 1 shift₃ shift₃ 6 1 i j ++
      sourceTerm 2 shift₄ shift₃ 7 1 i j ++ sourceTerm 1 shift₄ shift₄ 8 1 i j ++
      sourceTerm 1 1 end₈ 8 1 i j ++ sourceTerm 1 1 end₉ 9 1 i j)

theorem Frame.rows (g : Frame H N T c d t D E J) :
    Solution (inputs H N T J d c t D E) mainRows := by
  intro i j
  have hh : Represents (inputs H N T J d c t D E) (grid 0) H := g.grids (by decide)
  have hn : Represents (inputs H N T J d c t D E) (grid 1) N := g.grids (by decide)
  have ht : Represents (inputs H N T J d c t D E) (grid 2) T := g.grids (by decide)
  simp only [mainRows,row_append,weight_value _ hh (local_row hh ht 3 5),
    pad_value (local_row hn ht 4 5),weight_value _ hn (local_row hh hn 3 4),
    stretch_value,source_read,value_one,read_jacobian,read_shift₂,read_shift₃,read_shift₄,
    read_end₈,read_end₉,← entry_add]
  rw [← entry_scale,← entry_add]
  suffices hs : ∀ A : Plane K, A = 0 → entry A i j = 0 by
    apply hs
    simp only [map_mul,map_one,map_neg,map_intCast]
    have hg := g.equation
    unfold DoubleCover.equation drift at hg
    push_cast
    linear_combination y K*hg
  rintro _ rfl
  simp [entry]

/-- Subtract six times the linear coefficient of the cubic times the square
constraint from the other regularity equation. This removes the shift. -/
def system : System := fun i j =>
  if j = 16 then
    [(slot 0 2 0,slot 0 2 0,1),(slot 0 2 0,slot 0 0 1*shift₂,-2),
     (slot 0 0 1*shift₂,slot 0 0 1*shift₂,1),(slot 1 2 0,1,1),(slot 1 0 1,shift₂,-1)]
  else if j = 17 then
    [(slot 0 2 0,slot 1 0 1,3),(slot 0 0 1,slot 1 2 0,-3),(slot 2 0 1,1,1)]
  else if 40 ≤ j then [(i*j,1,1),(i,j,-1)]
  else mainRows i j

theorem Frame.solution (g : Frame H N T c d t D E J) :
    Solution (inputs H N T J d c t D E) system := by
  intro i j
  unfold system
  split_ifs
  · simp (disch := decide) [rowValue,value_mul,value_one,read_shift₂,readH,readN]
    linear_combination g.regular.square
  · simp (disch := decide) [rowValue,value_one,readH,readN,readT]
    linear_combination g.regular.mixed - 6*entry H 0 1*g.regular.square
  · simp [rowValue,value_mul,value_one]
  exact g.rows i j

end J2.TwoFiftyTwo.DoubleCover
