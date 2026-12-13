module

public import J2.Path.Column

/-! # Strict residue gaps on an intermediate side and at the crossing -/

@[expose] public section
noncomputable section
namespace J2
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H U R : Plane K} {z : K}
  {r s g M B p q u l D c k γ i j N E F : ℕ}

theorem PositiveSide.zero_gap (h : PositiveSide P Q H r s g M B p q u 1 l D c)
    (hz : (col H).rootMultiplicity 0 = q)
    (hg : γ = u+1) (he : D+g = B*γ)
    (hk : 0 < r*q) (hm : r*q < r*B) (hc : (c:ℤ) ≤ ↑(r*D:ℕ)+↑(s*D:ℕ))
    (hE : r*D+E = r*B*γ) (hF : s*D+F = s*B*γ)
    (hb : ((γ:ℤ)-c)*↑(r*B:ℕ) ≤ E) (hu : i+j+(r*B-1)*γ = s*B*γ)
    (ht : ((E:ℤ)+j-F)*↑(r*B:ℕ) < E)
    (hl : (c:ℤ)*↑(r*B-r*q:ℕ) ≤ ↑(r*D:ℕ))
    (hw : ((↑(r*D:ℕ):ℤ)+i-↑(s*D:ℕ))*↑(r*B-r*q:ℕ) < ↑(r*D:ℕ))
    (hi : i+2*(r*D) < N) :
    Vanishes (columnAt u (r*D) P) (columnAt u (s*D) Q) (r*q) N i := by
  have hp := h.first.bound
  have hq := h.second.bound
  obtain ⟨a,b,ha,_,h₁,_⟩ := h.powers
  rw [Nat.cast_one] at hp hq h₁
  obtain ⟨hn,hd,h₀⟩ := hp.column_base h.col_ne h.col_degree hz ha h₁
  have hs := columnAt_source hp hq h.minimal.keller h.source h.slope.le
  exact gap_at_zero (hp.column_at h.degrees.left (by rw [← mul_add,he,mul_assoc]) hg)
    (hq.column_at h.degrees.right (by rw [← mul_add,he,mul_assoc]) hg)
    hn hd h₀ hk hm (by omega) hs hc hE hF hb hu ht hl hw hi

theorem Branch.column_focus (h : Branch P Q H z g r s M B u 1 D c k)
    (t : Piece (columnAt u (r*D) P) (columnAt u (s*D) Q) U R (r*B) N)
    (hr : entry R i (r*B-1) = 0) (hk : 0 < r*k) (hm : r*k < r*B)
    (hi : i+2*(r*D) < N) (hl : (c:ℤ)*↑(r*B-r*k:ℕ) ≤ ↑(r*D:ℕ))
    (hw : ((↑(r*D:ℕ):ℤ)+i-↑(s*D:ℕ))*↑(r*B-r*k:ℕ) < ↑(r*D:ℕ)) :
    Vanishes (center (z^u) (columnAt u (r*D) P)) (center (z^u) (columnAt u (s*D) Q))
      (r*k) N i := by
  have hp := h.leading_left.bound
  have hq := h.leading_right.bound
  obtain ⟨a,b,ha,_,h₁,_⟩ := h.powers
  rw [Nat.cast_one] at hp hq h₁
  obtain ⟨hn,hd,h₀⟩ := hp.column_base h.col_ne h.col_degree h.col_order ha h₁
  have hs := columnAt_source hp hq h.minimal.keller h.edge.sum h.edge.slope.le
  exact t.isolate ((t.full_order (by omega) hn hd _).trans h₀) hk hm hi hr hs hl hw

end J2
