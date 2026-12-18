module

public import J2.Seven348.Cleared.Base
public import J2.DoubleSeven.Reciprocal

/-! # Reciprocal bounds for the last three cleared coefficients -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Cleared
open Polynomial Poles Residue
open scoped Classical

open TwoTwentyEight (Site weight_dvd)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R Z : Plane K}
    {f M B D E : K[X]} {J z r ε : K} {s : Finset K} {i j k n : ℕ}

open Moment

theorem Clearing.bounds (c : Clearing P Q Z s n) (h : Sites P Q R f J s M)
    (cap : Bound (axis 0) P 8) (cap' : Bound (axis 0) Q 12) :
    (coeffX Z 5).natDegree ≤ n-6 ∧ (coeffX Z 6).natDegree ≤ n-6 ∧
    (coeffX Z 7).natDegree ≤ n-6 ∧
    (coeffX Z 5*coeffX Z 7 - coeffX Z 6*coeffX Z 6).natDegree ≤ 2*n-24 := by
  have hp : Box P 8 48 := ⟨cap,h.table.monic.bound⟩
  have hq : Box Q 12 72 := ⟨cap',h.table.second.axis_of_level (by decide)⟩
  have hz := c.box
  have he := read_three hp ((den_box c.width).mul hq) hz (by decide) rfl (h := 0) (by omega)
    (by rw [pow_zero,one_mul]; exact c.relation)
  rw [(den_box c.width).turn_mul hq] at he
  obtain ⟨a,b,d⟩ := he
  have hs : Power (Moment.turn 8 48 P) (Moment.turn 0 n (den s)*Moment.turn 12 72 Q) 48 72 1 := by
    refine ⟨Moment.turn 12 72 Q,72,1,by rw [pow_one]; exact dvd_mul_left _ _,rfl,
      MvPolynomial.C (-J)*y K^2,?_⟩
    have ht := hp.turn_eqn hq h.equation (j := 2) (by decide)
    change localJac 48 72 _ _ = x K^119 * _
    change localJac 48 72 _ _ = MvPolynomial.C (-J)*x K^119*y K^2 at ht
    rw [ht]; ring
  have ho := hp.turn_top (by rw [show slice P 48 = 1 from h.table.monic.top]; simp)
  have hv (W : Plane K) (i : ℕ) (hi : i ≤ 7)
      (u : Mark (Moment.turn 8 48 P) W 8 (slice (Moment.turn 7 (n+24) Z) (7-i)))
      (r : Ratio (Moment.turn 8 48 P) W 48 72 1) : (coeffX Z i).natDegree ≤ n-6 := by
    apply (hz.degree (d := 30) hi ?_).trans (by omega)
    exact X_pow_dvd_iff.mpr fun _ hj => u.zero_ratio (by decide) ho r (by decide) (by omega)
  refine ⟨hv _ 5 (by decide) a hs.as_ratio,hv _ 6 (by decide) b (hs.as_ratio.multiply _),
    hv _ 7 (by decide) d ((hs.as_ratio.multiply _).multiply _),?_⟩
  apply (DoubleSeven.reverse_det (k := 72) (hz.right.horizontal_degree 5)
    (hz.right.horizontal_degree 6) (hz.right.horizontal_degree 7) ?_).trans (by omega)
  rw [← hz.reflection (by decide : 5 ≤ 7),← hz.reflection (by decide : 6 ≤ 7),
    ← hz.reflection (by decide : 7 ≤ 7)]
  exact X_pow_dvd_iff.mpr fun _ hj =>
    Hankel.bound (a.poly_unit ho) (b.poly_unit ho) (d.poly_unit ho)
      (by decide) hs.as_ratio (by decide) (by omega)

end J2.Seven348.Cleared
