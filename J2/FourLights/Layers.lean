module

public import J2.FourLights.Variation
public import J2.TwoRoots.Bracket
public import J2.Quintic.Shift

/-! # The first two moments force the second row at the octuple angle to vanish -/

@[expose] public section
noncomputable section
namespace J2.FourLights
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p z a b l : K}
    {f g L : K[X]} {D c m n i j q k N : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem jac_rows (h : localJac 4 6 P Q = MvPolynomial.C J) :
    (3*coeffX P 1*derivative (border Q)-6*derivative (coeffX P 1)*border Q +
      4*border P*derivative (coeffX Q 1)-5*derivative (border P)*coeffX Q 1 = 0) ∧
    (coeffX P 1 = 0 → coeffX Q 1 = 0 →
      2*coeffX P 2*derivative (border Q)-6*derivative (coeffX P 2)*border Q +
        4*border P*derivative (coeffX Q 2)-4*derivative (border P)*coeffX Q 2 = 0) := by
  rw [show MvPolynomial.C J = x K^0*vertical (C J) by simp] at h
  constructor
  · have he := congrArg (fun Z => coeffX Z 1) h
    simp only [coeffX_x_vertical] at he
    simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
      coeffX_dy,coeffX_radial] at he
    norm_num at he
    linear_combination he
  intro hp hq
  have he := congrArg (fun Z => coeffX Z 2) h
  simp only [coeffX_x_vertical] at he
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at he
  norm_num [hp,hq] at he
  linear_combination he

theorem Site.moment (h : Site P Q f J) (hq : q = 1 ∨ q = 2)
    (hv : AtIndex P (y K^q*Q) 24 128 (6+q) 0)
    (hz : ∀ j, 0 < j → j < q → coeffX (focus 2 3 16 P) j = 0) :
    let U := focus 2 3 16 P
    let V := focus 2 3 24 Q
    NoResidue (border U^2) (border U*(X^q*coeffX V q)-coeffX U q*(X^q*border V)) := by
  have hs := h.select (by omega) hv
  rw [← pow_one Q] at hs
  have hh := hs.weighted_child (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second
    (j := q) (by omega) (M := 4) (by omega)
  rw [pow_one,← vertical_X,← map_pow] at hh
  have hd := (h.at_zero h.root (by decide)).first.column_degree h.tie.ap h.tie.bp h.tie.first
  have he := hh.differential_of_gap (by omega) (by decide) hd (by omega) hz
  rwa [coeffX_vertical_mul,map_mul,border_vertical] at he

omit [CharZero K] [IsAlgClosed K] in
theorem first_gap (P Q : Plane K) :
    coeffX (Q^2-P^3) 1 = 2*border Q*coeffX Q 1 - 3*border P^2*coeffX P 1 := by
  rw [coeffX_sub,sq,pow_succ,first_product,first_product,map_pow,sq P,first_product]
  ring

theorem Site.flat (h : Site P Q f J)
    (h₁ : AtIndex P (y K^1*Q) 24 128 7 0) (h₂ : AtIndex P (y K^2*Q) 24 128 8 0) :
    coeffX (focus 2 3 16 P) 2 = 0 := by
  have hj : localJac 4 6 (focus 2 3 16 P) (focus 2 3 24 Q) = MvPolynomial.C (3*J) := by
    have he := inward_source h.tie.first h.tie.second h.equation
    norm_num [focus] at he ⊢
    exact he
  obtain ⟨u,L,hu,hn,e⟩ := h.angle
  have h₀ := h.small_gap
  rw [first_gap] at h₀
  have hl : (coeffX (focus 2 3 16 P) 1).natDegree ≤ 15 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rcases (show j = 16 ∨ 16 < j by omega) with rfl|hh
    · rw [row_entry h.tie.first]
      exact entry_zoom_zero _ (by decide) (by decide)
    exact coeff_eq_zero_of_natDegree_lt
      ((row_degree h.tie.first (by decide : 1+2*16 < 2*(16+1))).trans_lt hh)
  have hv := h.moment (.inl rfl) h₁ (by intros;omega)
  simp only [pow_one] at hv
  obtain ⟨hp,hq⟩ := first_zero e hu hn hl h₀ (jac_rows hj).1 hv
  refine second_zero e hu hn (row_degree h.tie.first (by decide)) ?_ ?_
    ((jac_rows hj).2 hp hq) (h.moment (.inr rfl) h₂ ?_)
  · apply X_pow_dvd_iff.mpr
    intro j hj
    rw [row_entry h.tie.first]
    exact entry_zoom_zero _ (by decide) (by interval_cases j <;> decide)
  · rw [row_entry h.tie.second]
    exact entry_zoom_zero _ (by decide) (by decide)
  intro j hj hk
  obtain rfl : j = 1 := by omega
  exact hp

end J2.FourLights
