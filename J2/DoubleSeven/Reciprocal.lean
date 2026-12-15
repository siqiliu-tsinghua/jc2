module

public import J2.DoubleSeven.First
public import J2.Hankel.Bound
public import J2.Moment.Paired
public import J2.TwoTwentyEight.Fifth

/-! # Degree eight for the reciprocal second determinant of two sevenfold poles -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}

open TwoTwentyEight Moment

omit [IsAlgClosed K] in
theorem Clearing.marks (t : Clearing P Q Z) (hp : Box P 8 40) (hq : Box Q 12 60)
    (hj : localJac 8 12 P Q = MvPolynomial.C J*x K^17) :
    ∃ B, Mark (Moment.turn 8 40 P) B 8 (slice (Moment.turn 7 34 Z) 2) ∧
      Mark (Moment.turn 8 40 P) (y K*B) 8 (slice (Moment.turn 7 34 Z) 1) ∧
      Mark (Moment.turn 8 40 P) (y K*(y K*B)) 8 (slice (Moment.turn 7 34 Z) 0) ∧
      Power (Moment.turn 8 40 P) B 40 60 1 := by
  have hz : Box Z 7 34 := ⟨t.xbound,t.ybound⟩
  have he := read_three hp (den_box.mul hq) hz (by decide) rfl (h := 0) rfl
    (by rw [pow_zero,one_mul]; exact t.relation)
  rw [den_box.turn_mul hq] at he
  refine ⟨_,he.1,he.2.1,he.2.2,Moment.turn 12 60 Q,60,1,
    by rw [pow_one]; exact dvd_mul_left _ _,rfl,?_⟩
  have ht := hp.turn_eqn hq hj (j := 2) (by decide)
  refine ⟨MvPolynomial.C (-J)*y K^2,?_⟩
  change localJac 40 60 _ _ = x K^99 * _
  change localJac 40 60 _ _ = MvPolynomial.C (-J)*x K^99*y K^2 at ht
  rw [ht]; ring

omit [CharZero K] [IsAlgClosed K] in
theorem reverse_det (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) (hp : p.natDegree ≤ n)
    (ht : X^k ∣ Hankel.det (reflect n f) (reflect n g) (reflect n p)) :
    (f*p-g*g).natDegree ≤ n+n-k := by
  apply reflected_bound (m := n+n) (n := k)
  · exact (natDegree_sub_le ..).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add hf hp))
      (natDegree_mul_le.trans (Nat.add_le_add hg hg)))
  rw [reflect_sub,reflect_mul _ _ hf hp,reflect_mul _ _ hg hg]
  exact ht

theorem Clearing.bounds_of (t : Clearing P Q Z) (he : localJac 8 12 P Q = MvPolynomial.C J*x K^17)
    (ht : (slice P 40).eval 0 = 1)
    (p : Box P 8 40) (q : Box Q 12 60) :
    (coeffX Z 5).natDegree ≤ 9 ∧ (coeffX Z 6).natDegree ≤ 9 ∧
    (coeffX Z 7).natDegree ≤ 9 ∧
    (coeffX Z 5*coeffX Z 7-coeffX Z 6*coeffX Z 6).natDegree ≤ 8 := by
  obtain ⟨B,a,b,c,s⟩ := t.marks p q he
  have ho := p.turn_top ht
  have hz : Box Z 7 34 := ⟨t.xbound,t.ybound⟩
  have hv (D : Plane K) (i : ℕ) (hi : i ≤ 7)
      (u : Mark (Moment.turn 8 40 P) D 8 (slice (Moment.turn 7 34 Z) (7-i)))
      (hs : Ratio (Moment.turn 8 40 P) D 40 60 1) : (coeffX Z i).natDegree ≤ 9 := by
    exact hz.degree (d := 25) hi (X_pow_dvd_iff.mpr fun _ hj =>
      u.zero_ratio (by decide) ho hs (by decide) (by omega))
  have hd : X^60 ∣ Hankel.det (slice (Moment.turn 7 34 Z) 2)
      (slice (Moment.turn 7 34 Z) 1) (slice (Moment.turn 7 34 Z) 0) := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    exact Hankel.bound (a.poly_unit ho) (b.poly_unit ho) (c.poly_unit ho)
      (by decide) s.as_ratio (by decide) (by omega)
  refine ⟨hv _ 5 (by decide) a s.as_ratio,hv _ 6 (by decide) b (s.as_ratio.multiply _),
    hv _ 7 (by decide) c ((s.as_ratio.multiply _).multiply _),?_⟩
  apply reverse_det (k := 60) (hz.right.horizontal_degree 5)
    (hz.right.horizontal_degree 6) (hz.right.horizontal_degree 7)
  rw [← hz.reflection (by decide : 5 ≤ 7),← hz.reflection (by decide : 6 ≤ 7),
    ← hz.reflection (by decide : 7 ≤ 7)]
  exact hd

theorem Clearing.bounds (t : Clearing P Q Z) (h : Twin P Q R f J)
    (p : Box P 8 40) (q : Box Q 12 60) :
    (coeffX Z 5).natDegree ≤ 9 ∧ (coeffX Z 6).natDegree ≤ 9 ∧
    (coeffX Z 7).natDegree ≤ 9 ∧
    (coeffX Z 5*coeffX Z 7-coeffX Z 6*coeffX Z 6).natDegree ≤ 8 :=
  t.bounds_of h.equation (by rw [show slice P 40 = 1 from h.table.monic.top]; simp) p q

end J2.DoubleSeven
