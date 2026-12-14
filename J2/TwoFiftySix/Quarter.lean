module

public import J2.GD.OrbitCubic.Sum
public import J2.GD.Simple34
public import J2.Poles.NestedSplit
public import J2.Residue.ConjugatePair
public import J2.Residue.ScaleZero
public import J2.Residue.RootSum

/-! # The three fourfold orbits at the split of slope five fourths -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftySix
open Polynomial Residue Poles Cluster Opposite

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {L f : Polynomial K} {z J v : K}

omit [CharZero K] [IsAlgClosed K] in
theorem scale_character {u b E : ℕ} (h : Cover.Character u b E P) (a : K) :
    Cover.Character u b E (MvPolynomial.C a*P) := by
  intro t ht
  rw [dilate,map_mul,subst_C,mul_left_comm,← dilate,h t ht]

theorem simple (h : Face 3 4 4 7 12 P Q f J) (hz : f.rootMultiplicity z = 1)
    (hv : Value (center z P) (center z Q) 3 128 7 v) :
    v^3*(eval z (derivative f))^4 = -J/12 := by
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  obtain ⟨A,B,R,he,hd,hr,ht⟩ := (h.chart hz (by decide)).contribution
    h.first h.second (h.centered z) (a := 7) (b := 2) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hg hv
  norm_num at he
  have hh := GD.simple34 he h.jn hd hr ht
  have h₀ : eval z (derivative f) = g.eval z := by rw [hg,pow_one]; simp [derivative_mul]
  rw [h₀]
  linear_combination hh/12

theorem fourfold (h : Face 3 4 4 7 12 P Q f J) (ho : Orbits f L 4 0)
    (hl : masses L = [1,1,1]) (hp : Cover.Character 3 4 0 P)
    (hq : Cover.Character 3 4 0 Q) (hv : AtIndex P Q 36 128 7 0) : False := by
  obtain ⟨w,hs,hw⟩ := hv.root_sum (r := 3) (m := 12) (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have ht (z : K) (hz : z ∈ f.roots.toFinset) :
      Value (center z P) (center z Q) 3 128 7 (w z) := by
    have hh := hw z ((mem_roots h.monic.ne_zero).mp (Multiset.mem_toFinset.mp hz))
    rw [(GD.OrbitCubic.unit_order ho hl hz).2] at hh
    exact hh
  obtain ⟨S,hS⟩ := h.clock
  apply GD.OrbitCubic.impossible hS ho h.monic hl (div_ne_zero (neg_ne_zero.mpr h.jn)
    (by norm_num : (12:K) ≠ 0)) hs
  · intro z hz y hy he
    exact Cover.agree hp hq (by decide) (a := 3) (by decide) (by decide) (by decide)
      (by decide) (GD.OrbitCubic.unit_order ho hl hz).1 he (ht z hz) (ht y hy)
  exact fun z hz => simple h (GD.OrbitCubic.unit_order ho hl hz).2 (ht z hz)

theorem quarter (h : Chart P Q 3 4 16 3 12) (t : Tie P Q 3 4 12 5 4)
    (u : Cut 3 4 16 3 12 5 4 4 7) (g : Split P Q H 3 4 12 5 4)
    (ho : Orbits (GD.unitLeading (col H)) L 4 0) (hl : masses L = [1,1,1])
    (hv : Value P Q 36 512 18 0) : False := by
  obtain ⟨a,b,J,ha,_,hc⟩ := normalized_child h t u g
  have hx := hv.next (by decide) t.ap t.bp t.first t.second (j := 7) (M := 128) rfl (by decide)
  exact fourfold hc ho hl
    (scale_character (t.first.focus_character_of_dvd t.bp (by decide) (by decide)) a)
    (scale_character (t.second.focus_character_of_dvd t.bp (by decide) (by decide)) b)
    (hx.scale_zero ha b)

end J2.TwoFiftySix
