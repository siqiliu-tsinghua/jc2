module

public import J2.Pair400.ShortRows
public import J2.TwoTwenty.Verify.Regular

/-! # 核验第二修正齐次方程的三个消元证书 -/

@[expose] public section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

open TwoTwenty.Verify Check.Packed

namespace Six

def code (u : ℕ → Expr) (i : ℕ) :=
  merge (merge (mul (startCode (i+2)) (u (i+2)))
    (mul (merge (middleCode (i+1)) (variableAt 11)) (u (i+1))))
    (mul (integer (endTerm 20 i) (variableAt 7)) (u i))

def tests (m n : ℕ) : List Expr :=
  let u := Verify.coeff m n
  [firstQuad,firstQuad,startCode 0,
    merge (mul (startCode 1) (u 1)) (merge (middleCode 0) (variableAt 11))] ++
    (List.range 4).map (code u)

variable {E : Type*} [Field E] [CharP E 31] {σ : ℕ → E} {p : Coords E}
    {k h : ℕ → E} {u w : ℕ → Expr} {m n : ℕ} {t : E}

theorem valid (e : Encoding σ p k h u w) (i : ℕ) :
    Represents σ (code u i) (sixRow 5 20 k p i) := by
  have he := (((e.start_ok (i+2)).times (e.head (i+2))).add
    (((e.middle_ok (i+1)).add e.c).times (e.head (i+1)))).add
    ((e.y.int (endTerm 20 (i:ℤ))).times (e.head i))
  unfold endTerm at he
  push_cast at he
  rw [sixRow,mul_comm p.y]
  exact he

theorem rows (hs : ShortRows 5 20 (family m n t).coeff p) :
    Relations (assign p t (fun _ => p.l)) 2 (tests m n) := by
  let z : ℕ → E := fun _ => p.l
  have hw (i : ℕ) (_ : 23 ≤ i) (_ : i < 31) :
      Represents (assign p t z) (mul (variableAt 19) (Verify.coeff m n i))
        (p.l*(family m n t).coeff i) :=
    (prime (assign p t z) (by decide : Nat.Prime 19)).times (assigned_coeff p t z _ _ i)
  have e := assigned (assigned_coeff p t z m n) hw
  intro r hr
  rw [tests,List.mem_append] at hr
  rcases hr with hr|hr
  · simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl|rfl|rfl
    · have he := (e.m.times e.y).sub e.a.sq
      rw [hs.square,sub_self] at he
      exact he
    · have he := e.start_ok 0
      rw [Nat.cast_zero,hs.zero] at he
      exact he
    · have he := ((e.start_ok 1).times (e.head 1)).add ((e.middle_ok 0).add e.c)
      rw [Nat.cast_one,Nat.cast_zero,hs.one] at he
      exact he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have he := valid e i
  rw [hs.rows i (List.mem_range.mp hi)] at he
  exact he

theorem eliminate (h : Feasible 5 20 (family m n t).coeff) {ps : List Expr}
    (extra : ∀ p, Relations (assign p t (fun _ => p.l)) 2 ps)
    {c : Proof} (hc : clears (tests m n ++ ps) 2 (lit 1) [7,11,13,17] c = true) :
    False := by
  obtain ⟨p,hp,hs⟩ := h
  have hr : Relations (assign p t (fun _ => p.l)) 2 (tests m n ++ ps) := by
    intro r h₁
    rcases List.mem_append.mp h₁ with hh|hh
    · exact rows hs r hh
    exact extra p r hh
  exact (tail_only hp hs.square hr (word_one t) one_ne_zero hc).1 hs.empty

theorem mixed (ht : cubic 1 t = 0) (p : Coords E) :
    Relations (assign p t (fun _ => p.l)) 2 [relation] := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  let σ := assign p t (fun _ => p.l)
  have he := Represents.constant (σ := σ)
    (poly_ok (Check.value σ 2) (fun i => [2,21,30,10][i]?.getD 0) 4)
  have h₂ : Check.value σ 2 = t := Check.value_prime σ (by decide : Nat.Prime 2)
  rw [h₂] at he
  have hh : ∑ j ∈ Finset.range 4, (([2,21,30,10][j]?.getD 0:ℕ):E)*t^j = 0 := by
    norm_num [Finset.sum_range_succ]
    unfold cubic at ht
    linear_combination ht
  rw [hh] at he
  exact he

end Six
end J2.Pair400
