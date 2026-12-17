module

public import J2.SixteenFive.Law
public import J2.Poles.Face
public import J2.PowerTrace.Budget
public import J2.Sixfold.Shift

/-! # The fivefold center at depth one half -/

@[expose] public section
noncomputable section
namespace J2.SixteenFive
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q R H U V : Plane K}
    {u v a b z w t J δ : K} {f g A B T L : K[X]} {m n i j l k : ℕ}
open scoped Classical
variable [CharZero K] [IsAlgClosed K]

/-- The first five rows of the central point are on the double cover.
The sixth moment is the only one that can also receive a side term. -/
structure Center (P Q : Plane K) (u J : K) (T : K[X]) : Prop where
  equations : Equations (T.coeff 3) (T.coeff 4) (T.coeff 5) (T.coeff 6) (J/11/u^5)
  value : ∀ {i j : ℕ} {v : K}, j ≤ 6 → 2*i ≤ 6+j → Value P (y K^j*Q) 10 100 i v →
    v = if 2*i = 6+j then u*T.coeff i else 0

theorem central (h : Face 2 3 8 28 16 P Q f J) (h₀ : f.rootMultiplicity 0 = 5)
    (hf : f = X^5*(X^11+C u)) : ∃ T, Center P Q u J T := by
  have hc := h.chart h₀ (by decide)
  obtain ⟨U,V,path,_,t⟩ := hc.forced (a := 1) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  have hh := t.endForm hc .refl h.first h.second (h.centered _)
    (g := X^11+C u) (by simpa using hf) (d := 11) rfl (by decide) rfl
  rw [show center 0 P = P by simp [center],show center 0 Q = Q by simp [center]] at hh t
  norm_num at hh
  obtain ⟨l,g,hr⟩ := hh.compress (q := 12) (by simp [h.jn]) (by decide)
    (by decide) (by decide) rfl
  obtain ⟨T,ht⟩ := GD.jet_exists (f := l) 1 7 (by decide : 0 < 2) hr.jet.base
  have dl : l.natDegree ≤ 5 := by have := hr.small.low; omega
  have dg : g.natDegree ≤ 7 := by have := hr.large.low; omega
  have hs := hr.high dl dg rfl rfl
  norm_num at hs
  refine ⟨T,?_,?_⟩
  · have hJ : J/11/u^5 = l.coeff 5*g.coeff 7 := by
      rw [hs]
      ring
    rw [hJ]
    exact equations hr.jet ht dl dg
  intro i j v hj hi hv
  obtain ⟨hy,he⟩ := MomentOrder.y_lead K 1 2 j
  obtain ⟨hb,hd⟩ := hy.initial_mul t.second
  split
  · obtain ⟨D,hD,hv',hd'⟩ := hv.leading (by decide) t.ap t.bp t.first hb
      (by omega) (by omega) hh.da
    rw [hd,he] at hd'
    have hm := hr.coefficient (v := v) (p := 1) (j := 1) (w := j) (d := i)
      (by decide) (by omega) (by omega) rfl (by omega) hD (by simpa using hv')
      (by simpa using hd') (ht.lower (by omega))
    apply mul_right_cancel₀ (pow_ne_zero 2 hr.unit)
    simp only [pow_one] at hm
    linear_combination -hm
  exact hv.early (by decide) t.ap t.bp t.first hb (by omega) (by omega)

end J2.SixteenFive
