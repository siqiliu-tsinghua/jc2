module

public import J2.TwoTwenty.Verify.Linear

/-! # Verifying the two homogeneous quadrics via the four prefix coefficients -/

@[expose] public section
namespace J2.TwoTwenty.Verify
open Check.Packed

def prefix1 (u : ℕ → Expr) :=
  merge (integer 5 (mul (variableAt 3) (u 1))) (integer (-20) (variableAt 5))

def prefix2 (u : ℕ → Expr) :=
  merge (integer 10 (mul (variableAt 3) (u 2)))
    (mul (minus (integer (-19) (variableAt 5)) (prefix1 u)) (u 1))

def prefix3 (u : ℕ → Expr) :=
  minus (merge (integer 15 (mul (variableAt 3) (u 3)))
    (mul (minus (integer (-18) (variableAt 5)) (prefix1 u)) (u 2)))
    (mul (prefix2 u) (u 1))

def prefix4 (u : ℕ → Expr) :=
  minus (minus (merge (integer 20 (mul (variableAt 3) (u 4)))
    (mul (minus (integer (-17) (variableAt 5)) (prefix1 u)) (u 3)))
    (mul (prefix2 u) (u 2))) (mul (prefix3 u) (u 1))

def firstSquare (u : ℕ → Expr) :=
  merge (merge (integer 25 (mul (square (u 1)) (variableAt 3)))
    (integer (-200) (mul (u 1) (variableAt 5)))) (integer 400 (variableAt 7))

def firstQuad := minus (mul (variableAt 3) (variableAt 7)) (square (variableAt 5))

def secondQuad (u : ℕ → Expr) :=
  let t := firstSquare u
  let b := prefix2 u
  let c := variableAt 11
  merge (merge (merge (merge (minus (merge (square c)
    (mul (merge (integer 3 b) (integer (-6) t)) c))
    (mul (variableAt 3) (prefix4 u))) (integer 6 (mul (prefix1 u) (prefix3 u))))
    (integer 3 (square b))) (integer (-15) (mul t b))) (integer 5 (square t))

variable {E : Type*} [Field E] [CharP E 31] {σ : ℕ → E} {p : Coords E}
  {k h : ℕ → E} {u w : ℕ → Expr}
namespace Encoding

theorem one (e : Encoding σ p k h u w) :
    Represents σ (prefix1 u) (entry1 5 20 k p) := by
  have he := ((e.m.times (e.head 1)).int 5).add (e.a.int (-20))
  rw [prefix1,entry1]
  convert he using 1
  push_cast
  ring

theorem two (e : Encoding σ p k h u w) :
    Represents σ (prefix2 u) (entry2 5 20 k p) := by
  have he := ((e.m.times (e.head 2)).int 10).add (((e.a.int (-19)).sub e.one).times (e.head 1))
  rw [prefix2,entry2]
  convert he using 1
  push_cast
  ring

theorem three (e : Encoding σ p k h u w) :
    Represents σ (prefix3 u) (entry3 5 20 k p) := by
  have he := (((e.m.times (e.head 3)).int 15).add
    (((e.a.int (-18)).sub e.one).times (e.head 2))).sub (e.two.times (e.head 1))
  rw [prefix3,entry3]
  convert he using 1
  push_cast
  ring

theorem four (e : Encoding σ p k h u w) :
    Represents σ (prefix4 u) (entry4 5 20 k p) := by
  have he := ((((e.m.times (e.head 4)).int 20).add
    (((e.a.int (-17)).sub e.one).times (e.head 3))).sub
    (e.two.times (e.head 2))).sub (e.three.times (e.head 1))
  rw [prefix4,entry4]
  convert he using 1
  push_cast
  ring

theorem sq (e : Encoding σ p k h u w) :
    Represents σ (firstSquare u) (squared 5 20 k p) := by
  have he := ((((e.head 1).sq.times e.m).int 25).add
    (((e.head 1).times e.a).int (-200))).add (e.y.int 400)
  rw [firstSquare,squared]
  convert he using 1
  push_cast
  ring

theorem second (e : Encoding σ p k h u w) :
    Represents σ (secondQuad u) (fourthForm 5 20 k p) := by
  have he := (((((e.c.sq.add (((e.two.int 3).add (e.sq.int (-6))).times e.c)).sub
    (e.m.times e.four)).add ((e.one.times e.three).int 6)).add
    (e.two.sq.int 3)).add ((e.sq.times e.two).int (-15))).add (e.sq.sq.int 5)
  rw [secondQuad,fourthForm]
  convert he using 1
  push_cast
  ring

end Encoding

def equations (u w : ℕ → Expr) (n : ℕ) : List Expr :=
  [firstQuad,secondQuad u,startCode 0,merge (mul (startCode 1) (u 1)) (middleCode 0)] ++
    (List.range n).map (rowCode u w)

theorem Encoding.relations (e : Encoding σ p k h u w) (hs : System 5 20 k h p)
    {n : ℕ} (hn : n ≤ 8) : Relations σ 2 (equations u w n) := by
  intro r hr
  rw [equations,List.mem_append] at hr
  rcases hr with hr|hr
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · have he := (e.m.times e.y).sub e.a.sq
      rw [hs.square,sub_self] at he
      exact he
    · have he := e.second
      rw [hs.fourth] at he
      exact he
    · have he := e.start_ok 0
      rw [Nat.cast_zero,hs.zero] at he
      exact he
    · have he := ((e.start_ok 1).times (e.head 1)).add (e.middle_ok 0)
      rw [Nat.cast_one,Nat.cast_zero,hs.one] at he
      exact he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have hj := (List.mem_range.mp hi).trans_le hn
  have he := e.row_ok i hj
  rw [hs.rows i hj] at he
  exact he

end J2.TwoTwenty.Verify
