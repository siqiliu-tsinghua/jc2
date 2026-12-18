module

public import J2.RatioMoment.Table
public import J2.RatioMoment.Zoom

/-! # The quadratic cover of the sextuple root in degree (96,352) -/

@[expose] public section
noncomputable section
namespace J2.Six352
open Polynomial Residue Poles MomentOrder Cluster RatioMoment
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V R H : Plane K} {z J : K} {f : K[X]} {i w : ℕ}

/-- The denominator is squared before passing from order 36 to the fourfold root. -/
structure Parent (P Q U V : Plane K) : Prop where
  control : Control P Q 48 48 88
  source : RationalSource P Q 48 88 3
  root : (border P).rootMultiplicity 0 = 36
  light : ∀ t : K, t ≠ 0 → (border P).rootMultiplicity t ≤ 12
  step : Step 2 36 66 P Q U V

/-- Through order 51 no tests are needed on the child. At the next two
orders the plain test suffices. -/
structure Child (U V : Plane K) : Prop where
  monic : (border U).Monic
  degree : (border U).natDegree = 36
  vanish : ∀ i ≤ 53, (52 ≤ i → ∀ j ≤ i, AtIndex U (y K^0*V) 36 256 j 0) → Quiet U V 256 i

namespace Parent

variable (h : Parent P Q U V) (g : Child U V)
include h g

private theorem test (hi : i ≤ 43) (prev : ∀ j < i, Quiet P Q 512 j)
    {v : K} (hw : i-41 ≤ w)
    (hv : Value (center 0 P) (y K^w*center 0 Q) 36 512 i v) : v = 0 := by
  simp only [center,map_zero,add_zero,subst_id] at hv
  by_cases he : 2*i+35 < w+66
  · apply hv.early (n := 2*i+36) (by decide) (by decide : 0 < 1) h.step.pos
      (by simpa using h.step.left) _ (by omega) (by omega)
    have hu := ((bound_y K (inward 1 2)).pow w).mul h.step.right
    exact hu.mono (by simp; omega)
  let t := 2*i-31-w
  have ht : t+w+31 = 2*i := by dsimp [t]; omega
  have hq := g.vanish t (by omega) (by
    intro hh j hj
    apply h.step.earlier h.control.monic h.root prev <;> omega)
  obtain ⟨a,ha,D,S,hs,he⟩ := h.step.descend hv (j := t) (M := 256) (by omega) (by omega)
  have hz := hq.entry (by decide : 0 < 36) (by omega) g.monic g.degree hs
  rw [slice_coeff,he] at hz
  exact (mul_eq_zero.mp hz).resolve_left ha

theorem quiet (hi : i ≤ 43) : Quiet P Q 512 i := by
  refine h.control.quiet (by omega) ?_
  intro j hj prev
  by_cases ht : 40 < j
  · exact sparse_target (toRatio h.source) (by decide) h.control.monic h.control.degree
      h.root (by decide) (fun t ht => by have := h.light t ht; omega)
      (by omega) (by omega) prev (d := j-41) (by omega) (fun _ _ => h.test g (hj.trans hi) prev)
  refine ⟨fun _ => 0,0,by simp,.inl rfl,?_⟩
  intro t hmem q v _ hq
  by_cases hz : t = 0
  · subst t
    rw [h.root] at hq
    exact h.test g (hj.trans hi) prev (by omega) hq
  exact ratio_light (h.source.centered t) (by omega) (l := 12) (by decide)
    (by omega) ((GD.root_mem h.control.monic.ne_zero).mp hmem) (h.light t hz) hq

theorem tests (hi : i ≤ 54) (hw : w ≤ 1) : AtIndex U (y K^w*V) 36 256 i 0 := by
  apply h.step.earlier h.control.monic h.root (i := 44) (N := 512)
    (fun k hk => h.quiet g (by omega)) <;> omega

end Parent

end J2.Six352
