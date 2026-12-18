module

public import J2.RatioMoment.Rounding
public import J2.RatioMoment.Ramified

/-! # The last six polynomial tests on the cubic cover -/

@[expose] public section
noncomputable section
namespace J2.TwentyOne360
open Polynomial Residue Poles
open scoped Classical

open MomentOrder RatioMoment Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H R : Plane K} {f : K[X]} {z J v : K} {i j w d : ℕ}

/-- At order fourteen only the first three tests are needed to separate the
children. Their vanishing gives an extra test at parent order twenty-two. -/
structure Below (U V : Plane K) : Prop where
  monic : (border U).Monic
  degree : (border U).natDegree = 63
  quiet : ∀ j ≤ 14, (j = 14 → ∀ w < 3, AtIndex U (y K^w*V) 63 256 14 0) →
    Quiet U V 256 j

structure Outer (P Q U V : Plane K) : Prop where
  window : Control P Q 81 54 72
  source : RationalSource P Q 54 72 2
  root : (border P).rootMultiplicity 0 = 63
  light : ∀ t, t ≠ 0 → (border P).rootMultiplicity t ≤ 18
  step : Ramified 2 3 63 84 P Q U V

namespace Outer

variable (h : Outer P Q U V) (g : Below U V)

include h in
omit [CharZero K] [IsAlgClosed K] in
private theorem zero (prev : ∀ j < i, Quiet P Q 256 j) (w : ℕ) :
    ∀ j < i, Value P (y K^w*Q) 63 256 j 0 := by
  intro j hj
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using
    (prev j hj).at_order h.window.monic h.root (by decide) w

include h g

private theorem local_test (hi : i ≤ 23) (prev : ∀ j < i, Quiet P Q 256 j)
    (hw : 3*i ≤ 57+2*w ∨ i = 22 ∧ 4 ≤ w)
    (hv : Value (center 0 P) (y K^w*center 0 Q) 63 256 i v) : v = 0 := by
  simp only [center,map_zero,add_zero,subst_id] at hv
  by_cases he : 3*i+124 < 2*(w+84)
  · apply hv.early (n := (3*i+124)/2+1) (by decide) h.step.ap h.step.bp h.step.left
      _ (by omega) (by omega)
    exact (((bound_y K (inward 2 3)).pow w).mul h.step.right).mono (by simp; omega)
  let j := 3*i-44-2*w
  have hj : j+2*(w+84) = 3*i+124 := by unfold j; omega
  have hq := g.quiet j (by omega) (by
    intro he k hk
    apply h.step.earlier (h.zero prev k) <;> omega)
  obtain ⟨a,ha,D,S,hs,he⟩ := h.step.descend hv (j := j) (M := 256) hj (by omega)
  have hz := hq.entry (by decide : 0 < 63) (by omega) g.monic g.degree hs
  rw [slice_coeff,he] at hz
  exact (mul_eq_zero.mp hz).resolve_left ha

theorem quiet (hi : i ≤ 23) : Quiet P Q 256 i := by
  refine h.window.quiet (by omega) ?_
  intro j hj prev
  have hv : (List.range 24).all (fun j => (List.range 7).any fun w =>
      room 81 63 54 72 j w && decide (3*j ≤ 57+2*w ∨ j = 22 ∧ 4 ≤ w)) = true :=
    by decide +kernel
  obtain ⟨w,_,ht⟩ := List.any_eq_true.mp (List.all_eq_true.mp hv j
    (List.mem_range.mpr (by omega)))
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  refine rounded h.source (by decide) (by decide) h.window.monic h.window.degree
    h.root (by decide) (fun t ht => by have := h.light t ht; norm_num; omega)
    (by omega) prev ht.1 ?_
  intro q v hq
  exact h.local_test g (by omega) prev (by omega)

theorem tests (hw : w < 6) : AtIndex U (y K^w*V) 63 256 15 0 := by
  apply h.step.earlier (i := 24) (h.zero (fun j hj => h.quiet g (by omega)) w) <;> omega

end Outer

end J2.TwentyOne360
