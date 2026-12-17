module

public import J2.Fifteen37.Four
public import J2.Fifteen37.Rows
public import J2.PowerTrace.Budget
public import J2.Path.Apply
public import J2.GD.Jet.Amplitude

/-! # Fifteenfold terminal point on the crossing of step four -/

@[expose] public section
noncomputable section
namespace J2.Fifteen37
open Polynomial Residue Poles Minors Hankel

variable {K : Type*} [Field K] {P Q R H U V : Plane K}
    {u v a b z w t J : K} {f g A B T : K[X]} {m n i j l k : ℕ}
open scoped Classical

def signal (u : K) (T : K[X]) (i : ℕ) := u*T.coeff (8+i)

theorem scaled (u : K) (T : K[X]) (i : ℕ) :
    minorAt (signal u T) i = u^2*minor T (8+i) := by
  simp only [minorAt,signal,minor,← Nat.add_assoc]
  ring

theorem read (h : GD.Terminal 2 3 15 2 37 A B f g u J)
    (hu : GD.Agree 12 (T*f) g) (hj : j ≤ 6) (he : 2*i = 16+j)
    (hv : Amplitude A (X^j*B) v) : v = signal u T (j/2) := by
  have hh := hv.compressed h.da
    (natDegree_mul_le.trans (by rw [natDegree_X_pow,h.db])) (by decide)
    (d := 8+j/2) (by omega) (by omega) h.bp (pow_ne_zero _ h.unit)
    h.small.eqn (h.large.shift h.db.le j).eqn (l := T)
    (by rw [mul_comm]; exact hu.symm.lower (by omega))
  rw [hh,signal,show u^3/u^2 = u by rw [pow_succ,mul_div_cancel_left₀ _ (pow_ne_zero _ h.unit)]]

variable [CharZero K] [IsAlgClosed K]

theorem Focus.fifteen (h : Focus 15 P Q R f J) : False := by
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

theorem exclude (g : Routed P Q H z 2 3 88 24 88 24 4 1 8 3 15 ⟨88,8,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := focus g.toBranch (by decide +kernel)
  exact h.fifteen

end J2.Fifteen37
