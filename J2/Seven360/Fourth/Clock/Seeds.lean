module

public import J2.Seven360.Fourth.Clock.Schema

/-! # Initial values for the two-point clock -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Clock

open Check Check.Packed

variable {K : Type*} [Field K] {t u v : K} {n w : ℕ}


/-- The first four scalar coefficients are fixed at the endpoints.
The last three are independent parameters. -/
structure Data where
  w : ℕ
  r : ℕ
  l : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

structure Models (d : Data) (m : Layers K) (t : K) : Prop where
  power : t^26 = (d.w:K)
  unit : (m 0).2 ≠ 0
  first : m 0 = (1,(d.r:K)*t^7)
  second : m 1 = (d.l+(d.r:K)*t^7+(d.a:K)*t^12,1+(d.b:K)*t^7+(d.c:K)*t^21)
  last : (m 3).1 = (m 3).2

def mon (k n : ℕ) := prod (lit k) (Packed.power n)
def seed (d : Data) : ℕ → Block
  | 0 => ([(1,lit 1)],[(1,mon d.r 7)])
  | 1 => ([(1,plus (plus (lit d.l) (mon d.r 7)) (mon d.a 12))],
          [(1,plus (plus (lit 1) (mon d.b 7)) (mon d.c 21))])
  | 2 => ([(3,lit 1)],[(5,lit 1)])
  | 3 => ([(7,lit 1)],[(7,lit 1)])
  | _ => ([],[])

def schemes (l : List (Codes × Codes)) (n : ℕ) : Block :=
  let x := l[n]?.getD ([],[])
  (openCodes x.1,openCodes x.2)

theorem schemes_ok (σ : ℕ → K) (l : List (Codes × Codes)) :
    ∃ g, Reads σ (schemes l) g := by
  have hh : ∀ n, ∃ x, Reveals σ (schemes l n) x := by
    intro n
    let c := l[n]?.getD ([],[])
    obtain ⟨u,hu⟩ := open_ok σ c.1
    obtain ⟨v,hv⟩ := open_ok σ c.2
    exact ⟨(u,v),hu,hv⟩
  exact Classical.axiomOfChoice hh

theorem const_ok {σ : ℕ → K} {y : Word} (h : Encodes (value σ 2) y u) :
    Means σ 2 [(1,y)] u := by simpa [value_one] using Means.atom (σ := σ) (k := 2) 1 h

theorem mon_ok (t : K) (k n : ℕ) : Encodes t (mon k n) ((k:K)*t^n) :=
  (constant t _).mul (power_ok t _)

theorem seed_ok {d : Data} {m : Layers K} (h : Models d m t) :
    ∃ σ f, value σ 2 = t ∧ Reads σ (seed d) f ∧ f 0 = m 0 ∧ expression m = expression f := by
  let σ : ℕ → K := fun k => if k = 2 then t else if k = 3 then (m 2).1 else
    if k = 5 then (m 2).2 else (m 3).1
  let f : Layers K := fun i => if i < 4 then m i else 0
  have h₀ : value σ 2 = t := value_prime σ (by decide)
  have h₁ : value σ 3 = (m 2).1 := value_prime σ (by decide)
  have h₂ : value σ 5 = (m 2).2 := value_prime σ (by decide)
  have h₃ : value σ 7 = (m 3).1 := value_prime σ (by decide)
  refine ⟨σ,f,h₀,?_,rfl,rfl⟩
  intro n
  by_cases hn : n < 4
  · simp only [f,ite_eq_left hn]
    interval_cases n
    · rw [h.first]
      exact ⟨const_ok (word_one _),const_ok (by rw [h₀];exact mon_ok _ _ _)⟩
    · rw [h.second]
      exact ⟨const_ok (by rw [h₀];exact ((constant t _).add (mon_ok t _ _)).add (mon_ok t _ _)),
        const_ok (by rw [h₀];exact ((word_one t).add (mon_ok t _ _)).add (mon_ok t _ _))⟩
    · exact ⟨h₁ ▸ Means.term σ 2 3,h₂ ▸ Means.term σ 2 5⟩
    exact ⟨h₃ ▸ Means.term σ 2 7,(h₃.trans h.last) ▸ Means.term σ 2 7⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
  rw [Nat.add_comm] at hn ⊢
  simp only [f,ite_eq_right hn]
  exact ⟨rfl,rfl⟩

end Clock

end Fourth

end J2.Seven360
