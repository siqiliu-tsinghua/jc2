module

public import J2.CommonRow.Ramified
import J2.Approx.Row
import J2.OneFortyFour.Column

/-! # The common divisibility constraint on two successive integral faces -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q U V H Z : Plane K} {z J α β : K} {f : K[X]}
    {m n r s w v a d e k b B D g u l c M i q : ℕ}

variable [CharZero K] [IsAlgClosed K] {A C : ℕ} {x : K}

omit [CharZero K] [IsAlgClosed K] in
private theorem starts (hf : f ≠ 0) (hz : f.rootMultiplicity z = k)
    (hp : ∃ p : K, p ≠ 0 ∧ border P = Polynomial.C p*f^r) : Starts (center z P) (r*k) := by
  obtain ⟨p,hp,hb⟩ := hp
  have hn := mul_ne_zero (C_ne_zero.mpr hp) (pow_ne_zero r hf)
  apply row_center_starts (by rwa [hb])
  rw [hb,rootMultiplicity_mul hn,rootMultiplicity_C,zero_add,order_pow hf,hz]

omit [CharZero K] [IsAlgClosed K] in
theorem Column.chart (h : Column r s D ((r+s)*D-c) P Q f)
    (hz : f.rootMultiplicity z = k) (hr : 1 < r) (hs : r < s)
    (hcop : r.Coprime s) (hh : D < c*k) (hc : c ≤ (r+s)*D) :
    Chart (center z P) (center z Q) r s D c k := by
  obtain ⟨J,hJ,hj⟩ := h.source
  refine ⟨hr,hs,hcop,h.dp,hh,hc,starts h.ne hz h.first,starts h.ne hz h.second,J,hJ,?_⟩
  rw [center,localJac_subst_y,hj]
  simp [y]

/-- If the crossing must split again, its index is nonintegral.
An exterior orbit and the crossing root constrain its denominator
simultaneously, even if neither multiplicity is coprime to the level. -/
theorem joint_index (h : Branch P Q H z g r s M B w 1 d e k)
    (t : PositiveSide P Q Z r s g A b M B u 1 l D C)
    (hx : (col Z).rootMultiplicity x = m) (hv : u = w+a) (hd : D = d+a*B)
    (hr : D*((r+s)*d-e) < ((r+s)*D-C)*d)
    (hs : Sieve.gridEnd r s d e 0 1 k = false) :
    ∃ i j : ℕ, i*d = D*j ∧ D ∣ i*m ∧ d ∣ j*k ∧ ¬ d ∣ j := by
  obtain ⟨α,β,J,ha,hb,hg⟩ := t.coordinates
  have hz := (GD.unit_order t.col_ne 0).trans t.col_zero
  have hB : 0 < B := lt_of_lt_of_le (by decide) h.edge.height
  have hl : B < b := by rw [t.rise]; exact Nat.lt_add_of_pos_right (Nat.mul_pos t.vp' t.pos)
  obtain ⟨i,hi⟩ := CommonRow.index hg (z := 0) (by rwa [hz]) (by rwa [hz])
  have hp : Bound (mixed u 1) P ↑(r*D:ℕ) := t.first.bound
  have hq : Bound (mixed u 1) Q ↑(s*D:ℕ) := t.second.bound
  obtain ⟨hp',hu⟩ := adjacent hp (by simpa only [Nat.cast_one] using h.leading_left.bound) hv hd α
  obtain ⟨hq',hv'⟩ := adjacent hq (by simpa only [Nat.cast_one] using h.leading_right.bound) hv hd β
  have hh := original h ha hb
  rw [← hu,← hv'] at hh
  have h₀ : center (0:K) = AlgHom.id K (Plane K) := by ext j; fin_cases j <;> simp [center]
  change Index _ _ _ _ (MvPolynomial.C α*columnAt u (r*D) P)
    (MvPolynomial.C β*columnAt u (s*D) Q) _ _ at hi
  obtain ⟨hi',j,he,hj⟩ := hi.descend (a := a) (b := 1) (c := 1) hz
    (by rw [h₀]; exact .refl) (by decide) (by rw [one_mul,hd,add_comm]) hr hp' hq' hh h.col_degree
  have hj' := hj.bound.eq_or_lt.resolve_left fun eq => by
    subst j
    have hc := h.chart
    have hd' := hj.direct h.col_order
      (hh.chart h.col_order hc.left hc.right hc.coprime hc.heavy hc.bound)
    simp [hs] at hd'
  refine ⟨i,j,he,?_,?_,hj.primitive hj'⟩
  · simpa only [GD.unit_order t.col_ne,hx] using hi.dvd hi' x
  simpa only [h.col_order] using hj.dvd hj' (z^w)

end J2.CommonRow
