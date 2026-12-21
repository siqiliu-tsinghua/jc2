module

public import J2.ThreeNinetyOne.Eleven.QuadEval
import J2.ThreeNinetyOne.Eleven.Quad51
import J2.ThreeNinetyOne.Eleven.Quad52
import J2.ThreeNinetyOne.Eleven.Quad61
import J2.ThreeNinetyOne.Eleven.Quad62

/-! # Exclusion of a separate quadratic or linear factor -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}


variable [CharP K 7]

namespace QuadCheck
open Check

def inputs (b c : K) (i : ℕ) := if i = 2 then b else c

omit [CharP K 7] in
theorem simple (b : K) (k z : ℕ) (h : Restricted (L (1:K)^k*quad b 0) (z:K)) :
    Zeroes (inputs b 0) (system k z []) := by
  apply system_ok
  have hb : value (inputs b 0) 2 = b := value_prime _ (by decide : Nat.Prime 2)
  rw [hb]
  exact h

omit [CharP K 7] in
theorem full (b c : K) (k z : ℕ) (h : Restricted (L (1:K)^k*quad b c) (z:K)) :
    Zeroes (inputs b c) (system k z [(3,1)]) := by
  apply system_ok
  have hb : value (inputs b c) 2 = b := value_prime _ (by decide : Nat.Prime 2)
  have hc : value (inputs b c) 3 = c := value_prime _ (by decide : Nat.Prime 3)
  simpa only [Check.eval,hb,hc,Int.cast_one,one_mul,add_zero] using h

theorem reject51 (h : Restricted (L (1:K)^5*quad b 0) 2) (hb : b ≠ 0) (hn : 1-b+0 ≠ 0) :
    False := by
  have hx := matchesRows_ok (simple b 5 2 (by simpa using h)) Case51.computed
  have hy := hx.modConsequence Case51.checked
  have he : value (inputs b 0) 2 = b := value_prime _ (by decide : Nat.Prime 2)
  have he' : value (inputs b 0) 4 = b*b := (value_mul _ 2 2).trans (by rw [he])
  simp only [Check.eval,he',he,Int.cast_one,Int.cast_neg,add_zero] at hy
  apply mul_ne_zero hb hn
  linear_combination hy

theorem reject52 (h : Restricted (L (1:K)^5*quad b c) 6) : False := by
  have hx := matchesRows_ok (full b c 5 6 (by simpa using h)) Case52.computed
  have hy := hx.modConsequence Case52.checked
  simp [Check.eval,value_one] at hy

theorem reject61 (h : Restricted (L (1:K)^6*quad b 0) 6) : False := by
  have hx := matchesRows_ok (simple b 6 6 (by simpa using h)) Case61.computed
  have hy := hx.modConsequence Case61.checked
  simp [Check.eval,value_one] at hy

theorem reject62 (h : Restricted (L (1:K)^6*quad b c) 3) (hn : 1-b+c ≠ 0) : False := by
  have hx := matchesRows_ok (full b c 6 3 (by simpa using h)) Case62.computed
  have hy := hx.modConsequence Case62.checked
  have hb : value (inputs b c) 2 = b := value_prime _ (by decide : Nat.Prime 2)
  have hc : value (inputs b c) 3 = c := value_prime _ (by decide : Nat.Prime 3)
  simp only [Check.eval,value_one,hb,hc,Int.cast_one,Int.cast_neg,add_zero] at hy
  apply hn
  linear_combination hy

end QuadCheck

theorem TestRow.contact [IsAlgClosed K] (ha : a ≠ 0) (ht : t.coeff 0 = 1)
    (hd : t.natDegree ≤ 2) (hl : 1 ≤ t.natDegree)
    (hk : k = 5 ∨ k = 6) (x : TestRow (L a^k*t) u v z) : t.eval (place a) = 0 := by
  by_contra hn
  obtain ⟨b,c,y,hb,hc,hp,hy,hr⟩ := x.normalize ha ht hd hl hn hk
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero K 7
  have h₂ : (2:K) ≠ 0 := char_ne 2 (by decide)
  rcases (show t.natDegree = 1 ∨ t.natDegree = 2 by omega) with h|h
  · rw [h] at hy
    rw [hc.mpr h] at hr hp hb
    rcases hk with rfl|rfl <;> push_cast at hy
    · have he : y = 2 := by apply mul_left_cancel₀ h₂; linear_combination hy
      rw [he] at hr
      exact QuadCheck.reject51 hr (hp.resolve_right (by simp)) hb
    have he : y = 6 := by apply mul_left_cancel₀ h₂; linear_combination hy-h₇
    rw [he] at hr
    exact QuadCheck.reject61 hr
  rw [h] at hy
  rcases hk with rfl|rfl <;> push_cast at hy
  · have he : y = 6 := by apply mul_left_cancel₀ h₂; linear_combination hy-h₇
    rw [he] at hr
    exact QuadCheck.reject52 hr
  have he : y = 3 := by apply mul_left_cancel₀ h₂; linear_combination hy
  rw [he] at hr
  exact QuadCheck.reject62 hr hb

end J2.ThreeNinetyOne.Eleven
