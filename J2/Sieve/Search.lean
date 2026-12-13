module

public import J2.Sieve.Edges

/-! # Combining the local necessary test with a total degree bound -/

@[expose] public section
namespace J2
namespace Sieve

structure Case where
  r : ℕ
  s : ℕ
  edge : Edge
  deriving DecidableEq, Repr

def atEdge (n : ℕ) (w : Edge) : List Case :=
  over (n/(w.M+w.B)) fun s =>
    (List.range s).flatMap fun r =>
      if 1 < r ∧ Nat.Coprime r s ∧ survives r s w.k w.D w.c w.k = true then
        [⟨r,s,w⟩]
      else []

def search (n : ℕ) : List Case := (edges (n/3)).flatMap (atEdge n)

end Sieve
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K} {g r s M B u v D c k n : ℕ}

theorem Branch.mem (h : Branch P Q H z g r s M B u v D c k) (hn : Q.totalDegree ≤ n) :
    (⟨r,s,⟨M,B,u,v,D,c,k⟩⟩ : Case) ∈ search n := by
  rw [h.degrees.right] at hn
  have hg : g ≤ n/3 := by
    rw [Nat.le_div_iff_mul_le (by decide),mul_comm]
    exact (Nat.mul_le_mul_right g h.degrees.three_le).trans hn
  have hs : s ≤ n/(M+B) := by
    rw [Nat.le_div_iff_mul_le (by have := h.edge.height; omega)]
    exact (Nat.mul_le_mul_left s h.edge.limit).trans hn
  refine List.mem_flatMap.mpr ⟨_,h.edge.mem hg,mem_over hs ?_⟩
  refine List.mem_flatMap.mpr ⟨r,List.mem_range.mpr h.degrees.lt,?_⟩
  simp [h.degrees.one_lt,h.chart.survives le_rfl]
  exact h.degrees.coprime

end J2
