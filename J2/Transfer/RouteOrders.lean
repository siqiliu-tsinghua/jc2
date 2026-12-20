module

public import J2.Transfer.Successive

/-! # Two divisibility conditions at every positive row of a route -/

@[expose] public section
noncomputable section
namespace J2.Arc
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {τ : ℤ} {v : Arc K τ}
  {E F A B D L r t c : ℤ} {n : ℕ} {z : K} {p f g j : Polynomial K}

variable [CharZero K]


variable [IsAlgClosed K]

theorem Route.both (hv : Route P E r v A p) (h : Tall P E c f)
    (k : Layer 0 1 F Q F g) (hz : z ≠ 0) (hn : (n:ℤ) = E+F-c)
    (he : localJac E F P Q = C z*x K^n) (hτ : 0 < τ) (hw : τ ≤ c) (x : K) :
    E ∣ F*(p.rootMultiplicity x:ℤ) ∧ E ∣ c*(p.rootMultiplicity x:ℤ) := by
  have l : Layer 0 1 (E+F) (localJac E F P Q) c (Polynomial.C z) := by
    rw [he]
    have ht := (layer_border (P := C z) (f := Polynomial.C z) (by simp)
      (Polynomial.C_ne_zero.mpr hz) c).pad (L := E+F) (by omega)
    rw [← hn,Int.toNat_natCast,mul_comm] at ht
    exact ht
  have hj : Guides P E (localJac E F P Q) (E+F-c) (c-c) := by
    intro w a b _ _ _ hq
    rw [he] at hq
    have hx : Top w (J2.x K) (w 0) :=
      top_of_homogeneous (isWeightedHomogeneous_X K w 0) (X_ne_zero _)
    rw [hq.unique ((hx.pow n).C_mul hz),hn]
    ring
  have hs : Along P E r (localJac E F P Q) (E+F-c) (c-c) τ := by
    rw [he,sub_self,← hn]
    intro w _ _ _
    exact (Estimate.unit n w).scale hz
  have hr : RowRel E (c-c) f (Polynomial.C z) := by rw [sub_self]; exact rowRel_C _ _ _
  exact ⟨(hv.follows h k l hr hj hs hτ hw).2 x, hv.orders_at h k hz hn he hτ hw x⟩

end J2.Arc
