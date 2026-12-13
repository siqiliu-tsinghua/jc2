module

public import J2.TwoHundred.Split
public import J2.Residue.Select

/-! # Normalized border and Jacobian on the next chart -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q H : Plane K}
  {r s D c k a b d e : ℕ}

theorem Split.normalized (g : Split P Q H r s k a b) (t : Tie P Q r s k a b) :
    let f := GD.unitLeading (col H)
    f.Monic ∧ f.natDegree = k ∧
    (∃ α : K, α ≠ 0 ∧ border (focus a b (r*k) P) = C α*f^r) ∧
    (∃ β : K, β ≠ 0 ∧ border (focus a b (s*k) Q) = C β*f^s) := by
  obtain ⟨α,β,ha,hb,h₁,h₂⟩ := g.powers
  have hn := g.col_ne t.bp
  refine ⟨GD.unit_monic hn,(GD.unit_degree hn).trans (g.degree t.bp),
    TwoHundred.scalar_lead hn ha ?_,TwoHundred.scalar_lead hn hb ?_⟩
  · rw [focus,t.first.border_reindex]
    change col (front P (r*k) a b) = _
    rw [h₁,map_mul,col_C,map_pow]
  · rw [focus,t.second.border_reindex]
    change col (front Q (s*k) a b) = _
    rw [h₂,map_mul,col_C,map_pow]

theorem Chart.focus_source [CharZero K] (h : Chart P Q r s D c k)
    (t : Tie P Q r s k a b) (u : Cut r s D c k a b d e) :
    Source (focus a b (r*k) P) (focus a b (s*k) Q) (r*d) (s*d) e := by
  obtain ⟨J,_,hj⟩ := Cluster.source h t u
  refine ⟨J,?_⟩
  rw [← Nat.cast_add,← add_mul,← Nat.cast_sub u.bound,Int.toNat_natCast,hj]

end J2
