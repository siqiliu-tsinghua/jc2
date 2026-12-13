module

public import J2.TwoTwenty.Verify.Coordinates

/-! # Certified elimination for the three ordinary one-parameter families -/

@[expose] public section
namespace J2.TwoTwenty.Verify
open Check.Packed

def regular (m n : ℕ) : List Expr :=
  equations (coeff (m*21%31) (n*21%31))
    (fun i => mul (variableAt 19) (coeff (m*12%31) (n*12%31) i)) 4

def relation : Expr := scalar (poly (fun i => [2,21,30,10][i]?.getD 0) 4)
def factor : Word := prod (plus indet (lit 30)) (plus indet (lit 30))

variable {E : Type*} [Field E] [CharP E 31] {m n : ℕ} {t : E}

theorem regular_relations {p : Coords E} (h : System 5 20
    (family (m*21%31) (n*21%31) t).coeff (family (m*12%31) (n*12%31) t).coeff p) :
    Relations (assign p t (fun _ => p.l)) 2 (regular m n) := by
  let z : ℕ → E := fun _ => p.l
  have hw (i : ℕ) (hi : 23 ≤ i) (hi' : i < 31) :
      Represents (assign p t z) (mul (variableAt 19) (coeff (m*12%31) (n*12%31) i))
        (p.l*(family (m*12%31) (n*12%31) t).coeff i) :=
    (prime (assign p t z) (by decide : Nat.Prime 19)).times (assigned_coeff p t z _ _ i)
  exact (assigned (assigned_coeff p t z _ _) hw).relations h (by decide : 4 ≤ 8)

theorem regular_false (h : Fits m n t) {d : Word} {y : E}
    (hd : Encodes t d y) (hy : y ≠ 0) {ps : List Expr}
    (extra : ∀ p, Relations (assign p t (fun _ => p.l)) 2 ps)
    {j : ℕ} {c : Proof} (hc : clears (regular m n ++ ps) j d [7,11,13,17,19] c = true) :
    False := by
  obtain ⟨p,hp,hs⟩ := h
  have hr : Relations (assign p t (fun _ => p.l)) 2 (regular m n ++ ps) := by
    intro r h₁
    rcases List.mem_append.mp h₁ with hh|hh
    · exact regular_relations hs r hh
    exact extra p r hh
  obtain ⟨hn,hz⟩ := tail_only hp hs.square hr hd hy hc
  have hm := hz 19 (by simp)
  rw [Check.value_prime _ (by decide : Nat.Prime 19)] at hm
  exact hn hm

theorem ten_ok {c : Proof}
    (hc : clears (regular 10 3 ++ []) 3 factor [7,11,13,17,19] c = true)
    (h : Fits 10 3 t) : t = 1 := by
  by_contra hn
  have hl : Encodes t (plus indet (lit 30)) (t-1) := by
    have he := (variable_word t).add (constant t 30)
    have hp : (31:E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 31
    convert he using 1
    push_cast
    linear_combination -hp
  exact regular_false h (hl.mul hl) (mul_ne_zero (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hn))
    (fun _ _ ht => by simp at ht) hc

theorem two_ok {c : Proof}
    (hc : clears (regular 2 3 ++ []) 3 (lit 1) [7,11,13,17,19] c = true)
    (h : Fits 2 3 t) : False :=
  regular_false h (word_one t) one_ne_zero (fun _ _ ht => by simp at ht) hc

theorem mixed_ok {c : Proof}
    (hc : clears (regular 10 2 ++ [relation]) 2 (lit 1) [7,11,13,17,19] c = true)
    (ht : cubic 1 t = 0) (h : Fits 10 2 t) : False := by
  refine regular_false h (word_one t) one_ne_zero ?_ hc
  intro p r hr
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

end J2.TwoTwenty.Verify
