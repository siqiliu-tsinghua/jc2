module

public import J2.Transfer.Translated

/-! # Both divisibility constraints after a translated outer face -/

@[expose] public section
noncomputable section
namespace J2.Arc
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q : Plane K} {τ : ℤ} {v : Arc K τ} {E F A r c : ℤ} {n : ℕ}
  {p f g : Polynomial K} {z : K}

theorem Focus.both (hv : v.Focus P E r A p) (h : Tall P E c f)
    (k : Layer 0 1 F Q F g) (hz : z ≠ 0) (hn : (n:ℤ) = E+F-c)
    (he : localJac E F P Q = C z*x K^n) (hτ : 0 < τ) (hw : τ ≤ v.s*c) (x : K) :
    E ∣ F*(p.rootMultiplicity x:ℤ) ∧ E ∣ c*(p.rootMultiplicity x:ℤ) := by
  refine ⟨?_,hv.orders_at h k hz hn he hτ hw x⟩
  have hg := (h.outer k hz hn he).1
  obtain ⟨t,ht⟩ := top_exists v.outer k.top.nonzero
  have hy : 0 < v.outer 1 := hτ
  have ha := hg hy hv.outerPos hv.outerTop ht
  have hl : c ≤ E+F := by omega
  have hu : Guides P E (localJac E F P Q) (E+F-c) (c-c) := by
    intro w a b _ _ _ hq
    rw [he] at hq
    have hx : Top w (J2.x K) (w 0) :=
      top_of_homogeneous (isWeightedHomogeneous_X K w 0) (X_ne_zero _)
    rw [hq.unique ((hx.pow n).C_mul hz),hn]
    ring
  have hj := Estimate.unit n v (K := K) (E := E) (A := A)
  have hj' : v.Estimate E A (localJac E F P Q) (E+F-c) (c-c) := by
    rw [he,sub_self,← hn]
    exact hj.scale hz
  obtain ⟨_,hi,hi'⟩ := h.gap hu (by
    rw [he]; exact mul_ne_zero (C_ne_zero.mpr hz) (pow_ne_zero _ (X_ne_zero _)))
    hl hy hv.outerPos hv.outerTop ht ha
  exact (hv.follows ht h.pos h.defect (hv.outerTop.localRel ht hi hi') ha hl hj' hw).2 x

end J2.Arc
