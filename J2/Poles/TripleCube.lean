module

public import J2.OneFifty.Terminal
public import J2.Poles.EndForm

/-! # The cubic numerator at a triple terminal point -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K} {D c a d N i : ℕ}

/-- On a two-step terminal grid the first possible coefficient of the cube
quotient at a triple point cannot vanish. -/
theorem Chart.triple_cube (h : Chart P Q 2 3 D c 3) (t : Tie P Q 2 3 3 a 2)
    (hd : 2*D = a*3+d) (hn : 0 < d) (he : 2*(5*D-c)+a = a*15)
    (hi : 2*i+a*5 = a*27) (hN : a*6+(a*27+1) ≤ 2*N)
    (hv : Value P (Q^3) 6 N i 0) : False := by
  have ha := h.first.column_degree t.ap t.bp t.first
  have hb := h.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hr,hs,ht⟩ := hv.power_leading (by decide) t.ap t.bp t.first t.second hi hN ha
  obtain ⟨J,hJ,hj⟩ := h.equation
  have hx := t.end_eqn hj hd hn he
  refine OneFifty.normalized ha hb ?_ ?_ (J := 2*J/d) (by simpa [initialCol] using hx)
    (by simp [hJ,hn.ne']) ?_ ht
  · intro j h₀ h₂ h₄ h₆
    rcases le_or_gt j 6 with hj|hj
    · apply t.first.initial_gap t.coprime hj
      omega
    exact coeff_eq_zero_of_natDegree_lt (ha.trans_lt hj)
  · intro j h₁ h₃ h₅ h₇ h₉
    rcases le_or_gt j 9 with hj|hj
    · apply t.second.initial_gap t.coprime hj
      omega
    exact coeff_eq_zero_of_natDegree_lt (hb.trans_lt hj)
  · intro j hj
    rcases hj.eq_or_lt with rfl|hj
    · exact hs.trans (zero_mul _)
    exact (degree_lt_iff_coeff_zero R 6).mp hr j hj

end J2
