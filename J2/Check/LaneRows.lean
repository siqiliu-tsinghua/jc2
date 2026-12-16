module

public import J2.Check.Lanes.Power
public import J2.Check.Step

/-! # Substituting solved entries into quadratic rows in two packed variables -/

@[expose] public section
noncomputable section
namespace J2.Check.Lanes

/-- A missing assignment acts as the identity. A nonunit denominator
also leaves the variable untouched. -/
def factor (p x y : ℕ) (db : Book) (m : ℕ) : Expr :=
  let t := lookup m db
  if t.1 == 1 then gather p x y t.2 else gather p x y [(m,1)]

def row (p x y : ℕ) (db : Book) : Row → Expr
  | [] => []
  | (m,n,a)::r =>
      let f := mul (factor p x y db m) (factor p x y db n)
      merge (scale 1 (.lit (a%(p:ℤ)).toNat) f) (row p x y db r)

def residual (p x y : ℕ) (db : Book) (r : Row) (q : Check.Sum) :=
  vanish p (merge (row p x y db r) (gather p x y (times (1,-1) q)))

variable {K : Type*} [Field K] {σ : ℕ → K} {p x y i j : ℕ}
    {db : Book} {S : System} {q : Check.Sum} [CharP K p]

theorem factor_ok (h : Holds σ db) (hp : 0 < p) (x y m : ℕ) :
    Means σ (value σ x) (value σ y) (factor p x y db m) (value σ m) := by
  simp only [factor,beq_iff_eq]
  split
  · rename_i he
    have ht := gather_ok σ hp x y (lookup m db).2
    rwa [h.lookup m,he,Nat.cast_one,one_mul] at ht
  simpa only [Check.eval,Int.cast_one,one_mul,add_zero] using gather_ok σ hp x y [(m,1)]

theorem row_ok (h : Holds σ db) (hp : 0 < p) (x y : ℕ) (r : Row) :
    Means σ (value σ x) (value σ y) (row p x y db r) (rowValue σ r) := by
  induction r with
  | nil => exact .nil
  | cons t r ih =>
    obtain ⟨m,n,a⟩ := t
    have ht := ((factor_ok h hp x y m).prod (factor_ok h hp x y n)).times
      (Cell.lit_ok _ _ (a%(p:ℤ)).toNat) 1
    rw [value_one,one_mul,Packed.char_cast hp,← mul_assoc] at ht
    exact ht.add ih

theorem residual_zero (h : Solution σ S) (hd : Holds σ db) (hp : 0 < p) (hq : p ≤ 256)
    (he : residual p x y db (S i j) q = true) : Check.eval σ q = 0 := by
  have ht := ((row_ok hd hp x y (S i j)).add
    (gather_ok σ hp x y (times (1,-1) q))).zero_byte hq he
  simpa [h i j,eval_times,value_one] using ht

end J2.Check.Lanes
