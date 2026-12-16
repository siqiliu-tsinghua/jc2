module

public import J2.RatioMoment.Table
public import J2.RatioMoment.Zoom

/-! # Parent tests at the ninefold cluster of height twelve -/

@[expose] public section
noncomputable section
namespace J2.NineSeven
open Polynomial Residue Poles MomentOrder Cluster RatioMoment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V R H : Plane K} {z J : K} {f : K[X]} {b i j w L N : ℕ}

open scoped Classical

/-- At height twelve both ratios use the same denominator order after
taking the third power for r = 2 and the second power for r = 3. -/
structure Parent (b : ℕ) (P Q U V : Plane K) : Prop where
  control : Control P Q 72 72 84
  source : RationalSource P Q 72 84 3
  root : (border P).rootMultiplicity 0 = 54
  light : ∀ t : K, t ≠ 0 → (border P).rootMultiplicity t ≤ 18
  step : Step b 54 63 P Q U V
  small : b ≤ 2

/-- To prove quietness at a parent row i, at most q lower monomials
are needed on its child. All of them come from earlier parent rows. -/
structure Child (b L N : ℕ) (U V : Plane K) : Prop where
  min : 31 ≤ N
  max : N ≤ 300
  monic : (border U).Monic
  degree : (border U).natDegree = 54
  vanish : ∀ i ≤ L, ∀ q t : ℕ, (3*i-37)/4 ≤ q → t+q+10 = b*i →
    (∀ j ≤ t, ∀ w < q, AtIndex U (y K^w*V) 54 N j 0) → Quiet U V N t

namespace Parent

variable (h : Parent b P Q U V)
include h

omit [CharZero K] [IsAlgClosed K] in
private theorem large (hi : i ≤ 20) {v : K} (hh : b*i+53 < w+63)
    (hv : Value P (y K^w*Q) 54 512 i v) : v = 0 := by
  have hb := h.step.pos
  have hs := h.small
  have hm : b*i ≤ 40 := by
    exact (Nat.mul_le_mul hs hi).trans (by decide)
  apply hv.early (n := b*i+54) (by decide) (by decide : 0 < 1) hb
    (by simpa using h.step.left) _ (by omega) (by omega)
  have hw := ((bound_y K (inward 1 b)).pow w).mul h.step.right
  exact hw.mono (by simp; omega)

private theorem test (hh : Child b L N U V) (hl : L ≤ 20) (hi : i ≤ L)
    (prev : ∀ j < i, Quiet P Q 512 j) {v : K} (hw : (3*i-37)/4 ≤ w)
    (hv : Value (Residue.center 0 P) (y K^w*Residue.center 0 Q) 54 512 i v) : v = 0 := by
  simp only [Residue.center,map_zero,add_zero,subst_id] at hv
  by_cases he : b*i+53 < w+63
  · exact h.large (hi.trans hl) he hv
  have hm : b*i ≤ 40 := (Nat.mul_le_mul h.small (hi.trans hl)).trans (by decide)
  let t := b*i-10-w
  have ht : t+w+10 = b*i := by dsimp [t]; omega
  have hb := h.step.pos
  have hN := hh.min
  have hN' := hh.max
  have hq := hh.vanish i hi w t hw ht (by
    intro j hj p hp
    apply h.step.earlier h.control.monic h.root prev <;> omega)
  obtain ⟨a,ha,D,S,hs,he⟩ := h.step.descend hv (j := t) (M := N) (by omega) (by omega)
  have hz := hq.entry (by decide : 0 < 54) (by omega) hh.monic hh.degree hs
  rw [slice_coeff,he] at hz
  exact (mul_eq_zero.mp hz).resolve_left ha

theorem quiet (hh : Child b L N U V) (hl : L ≤ 20) (hi : i ≤ L) :
    Quiet P Q 512 i := by
  refine h.control.quiet (by omega) ?_
  intro j hj prev
  by_cases ht : 12 < j
  · exact sparse_target (toRatio h.source) (by decide) h.control.monic h.control.degree
      h.root (by decide) (fun t ht => by have := h.light t ht; omega)
      (by omega) (by omega) prev (d := (3*j-37)/4) (by omega) (fun _ _ => h.test hh hl (hj.trans hi) prev)
  refine ⟨fun _ => 0,0,by simp,.inl rfl,?_⟩
  intro t hmem q v _ hq
  by_cases hz : t = 0
  · subst t
    rw [h.root] at hq
    exact h.test hh hl (hj.trans hi) prev (by omega) hq
  exact ratio_light (h.source.centered t) (by omega) (l := 18) (by decide)
    (by omega) ((GD.root_mem h.control.monic.ne_zero).mp hmem) (h.light t hz) hq

theorem next (hh : Child b L N U V) (hl : L ≤ 20) (hw : w ≤ 6)
    (hi : i+w+10 ≤ b*L) : AtIndex U (y K^w*V) 54 N i 0 := by
  have hb := h.step.pos
  have hN := hh.max
  apply h.step.earlier h.control.monic h.root (i := L+1) (N := 512)
    (fun j hj => h.quiet hh hl (by omega))
  · omega
  · rw [Nat.mul_succ]; omega
  · omega

end Parent

end J2.NineSeven
