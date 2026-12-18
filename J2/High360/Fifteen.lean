module

public import J2.High360.Spot
public import J2.Fifteen37.End

/-! # The fifteenth order position -/

@[expose] public section
noncomputable section
namespace J2.High360
open Polynomial Poles Residue
open scoped Classical

open Minors Hankel Fifteen37
variable {K : Type*} [Field K] {P Q R H U V : Plane K}
    {u v a b z w t J δ : K} {f g A B T L : K[X]} {m n i j l k : ℕ} {M : ℕ → K[X]}
variable [CharZero K] [IsAlgClosed K]

theorem Spot.fifteen (h : Spot 15 P Q R f J M) : False := by
  have hc := h.chart h.order (by decide)
  obtain ⟨U,V,path,_,t⟩ := hc.forced (a := 1) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero 0
  rw [h.order] at hF
  have hh := t.endForm hc .refl h.first h.second (h.centered _) hF (d := 1) rfl (by decide) rfl
  rw [show center 0 P = P by simp [center],show center 0 Q = Q by simp [center]] at hh t
  obtain ⟨l,g,hr⟩ := hh.compress (q := 37) (by norm_num [h.jn]) (by decide)
    (by decide) (by decide) rfl
  obtain ⟨W,hw⟩ := Good.quotient_jet hr.small.base 12 g
  refine h.blocked (.inl rfl) (μ := signal (F.eval 0) W) ?_ ?_
  · rw [scaled,scaled]
    have hn := pow_ne_zero 2 hr.unit
    exact mul_ne_zero (mul_ne_zero hn (rows hr hw (.inl rfl)))
      (mul_ne_zero hn (rows hr hw (.inr rfl)))
  intro j i v hj hi hv
  obtain ⟨hy,he⟩ := MomentOrder.y_lead K 1 2 j
  obtain ⟨hb,hd⟩ := hy.initial_mul t.second
  split
  · obtain ⟨D,hD,hv',hd'⟩ := hv.leading (by decide) t.ap t.bp t.first hb
      (by omega) (by omega) hh.da
    rw [hd,he] at hd'
    refine read hr hw hj (by omega) ⟨D,?_,?_,hd'⟩
    · rw [hh.da]
      by_cases hz : D = 0
      · simp [hz]
      exact (natDegree_lt_iff_degree_lt hz).mpr hD
    rw [leadingCoeff,hh.da]
    exact hv'
  exact hv.early (by decide) t.ap t.bp t.first hb (by omega) (by omega)

theorem track110 (g : Routed P Q H z 2 3 96 24 88 24 4 1 8 3 15
    ⟨88,8,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,h⟩ := spot g (by decide +kernel)
  exact h.fifteen

end J2.High360
