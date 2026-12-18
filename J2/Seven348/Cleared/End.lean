module

public import J2.Seven348.Cleared.Rows

/-! # Three sevenfold poles and the cubic denominator -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Cleared
open Polynomial Poles Residue
open scoped Classical

open TwoTwentyEight (Site weight_dvd)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R Z : Plane K}
    {f M B D E : K[X]} {J z r ε : K} {s : Finset K} {i j k n : ℕ}

def base (r : K) := X*(X-1)*(X-C r)

structure Rows (f : K[X]) (r J : K) (M B D E : K[X]) : Prop where
  monic : M.Monic
  degree : M.natDegree = 3
  factor : f = base r^7*M
  first : B.natDegree ≤ 3
  second : D.natDegree ≤ 9
  third : E.natDegree ≤ 15
  det : (B*E-D*D).natDegree ≤ 6
  read : ∀ z : K, (base r).eval z = 0 →
    Reading ((derivative (base r)).eval z) (M.eval z) J (B.eval z) (D.eval z) (E.eval z)

omit [CharZero K] [IsAlgClosed K] in
theorem roots (h : Triple P Q R f J r) :
    ({r,1,0} : Finset K).card = 3 ∧ nodes {r,1,0} = base r := by
  simp [nodes,base,h.nz,h.ne]
  ring

omit [CharZero K] in
theorem triple (h : Triple P Q R f J r) : ∃ M, Sites P Q R f J {r,1,0} M := by
  apply sites h.toPair
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact h.third
    · exact h.rightRoot
    exact h.leftRoot
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
  exact h.simple _ hz.2.2 hz.2.1 hz.1

theorem gather (h : Triple P Q R f J r) (hp : Bound (axis 0) P 8)
    (hq : Bound (axis 0) Q 12) : ∃ M B D E, Rows f r J M B D E := by
  obtain ⟨M,t⟩ := triple h
  obtain ⟨B,D,E,v⟩ := t.expansion hp hq
  obtain ⟨hc,hs⟩ := roots h
  have hd := h.degree
  rw [t.factor,natDegree_mul ((nodes_monic _).pow _).ne_zero t.top.ne_zero,
    natDegree_pow,nodes_degree,hc] at hd
  have he := v.det
  rw [hc] at he
  refine ⟨M,B,D,E,t.top,by omega,by rw [← hs,t.factor],?_,?_,?_,by omega,?_⟩
  · exact v.first.trans (by rw [hc])
  · exact v.second.trans (by rw [hc])
  · exact v.third.trans (by rw [hc])
  intro z hz
  rw [← hs] at hz ⊢
  exact v.read _ (by by_contra hn; exact nodes_eval hn hz)

end J2.Seven348.Cleared
