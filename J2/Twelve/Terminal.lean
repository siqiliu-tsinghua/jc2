module

public import J2.Twelve.Seventh
public import J2.Poles.NestedSplit
public import J2.Residue.WeightedChild
public import J2.Cover.Recover

/-! # Nonvanishing at the triple endpoints of the twelvefold column -/

@[expose] public section
noncomputable section
namespace J2.Twelve
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem swap_path {r s c k m N p : ℕ} (h : Shifts r s c k P Q U V)
    (hm : 0 < m) (v₀ : Value Q (P^p) m N i v) : Value V (U^p) m N i v := by
  induction h with
  | refl => exact v₀
  | push _ tie _ _ _ ih =>
    simpa only [map_pow] using ih.shift hm tie.ap _

theorem terminal (h : Chart P Q 2 3 14 7 3) (hv : Value Q (P^7) 9 256 153 0) : False := by
  obtain ⟨U,V,path,g,t⟩ := h.forced (by decide +kernel)
    (by decide : Nat.Coprime 9 2) (by decide)
  have ha := g.first.column_degree t.ap t.bp t.first
  have hb := g.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hr,he,hd⟩ := (swap_path path (by decide) hv).power_leading
    (by decide) t.ap t.bp t.second t.first rfl (by decide) hb
  obtain ⟨J,hn,hj⟩ := g.equation
  have ht := t.end_eqn hj (d := 1) rfl (by decide) rfl
  refine normalized ha hb ?_ ?_ (J := 2*J) (by simpa [initialCol] using ht)
    (by simp [hn]) ?_ hd
  · intro j h₀ h₂ h₄ h₆
    rcases le_or_gt j 6 with hl|hl
    · apply t.first.initial_gap t.coprime hl
      omega
    exact coeff_eq_zero_of_natDegree_lt (ha.trans_lt hl)
  · intro j h₁ h₃ h₅ h₇ h₉
    rcases le_or_gt j 9 with hl|hl
    · apply t.second.initial_gap t.coprime hl
      omega
    exact coeff_eq_zero_of_natDegree_lt (hb.trans_lt hl)
  intro j hj
  rcases hj.eq_or_lt with rfl|hj
  · exact he.trans (zero_mul _)
  exact (degree_lt_iff_coeff_zero R 9).mp hr j hj

end J2.Twelve
