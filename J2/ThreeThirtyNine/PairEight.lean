module

public import J2.ThreeThirtyNine.Eight
public import J2.RatioMoment.Heavy
public import J2.Path.Apply

/-! # Two tests separate both eightfold roots on the height twenty-four face -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyNine
open Polynomial Residue Poles Cluster MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

open scoped Classical

omit [CharZero K] in
/-- A strict count of the heavy group leaves at least one light root.
Its multiplicity gives the reduction index at either eightfold root. -/
private theorem light_root {f : K[X]} {J : K}
    (h : RatioMoment.Heavy 2 3 8 3 24 8 2 1 1 P Q f J z) :
    ∃ t : K, f.rootMultiplicity t ∣ 2 := by
  by_contra! hn
  have hc (t : K) (ht : t ∈ f.roots.toFinset) : f.rootMultiplicity t = 8 := by
    have := (GD.root_mem h.monic.ne_zero).mp ht
    rcases h.masses t with hh|hh
    · exact False.elim (hn t (by
        rcases (show f.rootMultiplicity t = 1 ∨ f.rootMultiplicity t = 2 by omega) with e|e <;> simp [e]))
    exact hh
  have he : group f 8 = f.roots.toFinset := by
    exact Finset.filter_true_of_mem hc
  have hh := h.count
  rw [← h.degree,← GD.degree_sum,he,← smul_eq_mul,← Finset.sum_const] at hh
  exact hh.not_ge (Finset.sum_le_sum (fun t ht => (hc t ht).le))

theorem joined_pair_eight {f : K[X]} {J : K}
    (h : RatioMoment.Heavy 2 3 8 3 24 8 2 1 1 P Q f J z) : False := by
  obtain ⟨w,hw⟩ := light_root h
  have hn (t : K) : Parent (center t P) 2 8 2 :=
    parent_of_order (by decide) h.monic.ne_zero h.first hw t
  have ht : RatioMoment.Control P Q 48 16 24 := by simpa using h.window
  have hc : (group f 8).card ≤ 2 := by have := h.count; omega
  have quiet (i : ℕ) (hi : i ≤ 9) : Quiet P Q 100 i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      let l := if i = 9 then 1 else 0
      have hl : i = 9 → l = 1 := by simp [l]
      apply RatioMoment.separate_group (w := l) (by decide) (by omega) h.first h.monic ht.degree hc
      · intro t hp q v hq hv
        rcases h.masses t with he|he
        · exact light (h.source.centered t).single (by omega) (l := 4)
            (by decide) (by omega) (by omega) (by omega) hv
        rw [he] at hv
        exact weighted_before_nine (h.chart he (by decide)) (hn t) hi (by have := hq he; omega) hv
      intro j hj
      dsimp [l] at hj
      apply ht.vanish (by omega) (fun s hs => ih s hs (by omega))
      split at hj <;> omega
  have ho : (border P).rootMultiplicity z = 16 := by
    rw [h.first,order_pow h.monic.ne_zero,h.root]
  have hv := (quiet 9 le_rfl).at_order ht.monic ho (by decide) 0
  rw [pow_zero,one_mul] at hv
  exact TwoSixteen.inner (h.chart h.root (by decide)) (hn z) hv

theorem pair_eight (g : Routed P Q H z 2 3 88 24 88 24 4 1 8 3 8 ⟨88,8,[]⟩) : False := by
  obtain ⟨U,V,f,J,x,h⟩ := RatioMoment.input g.toBranch g.centered (n := 1) (p := 1)
    (e := 12) (l := 2) (by decide) (by decide) rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)
  exact joined_pair_eight h

end J2.ThreeThirtyNine
