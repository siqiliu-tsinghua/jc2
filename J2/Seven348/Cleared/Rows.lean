module

public import J2.Seven348.Cleared.Angle
public import J2.Seven348.Cleared.Reciprocal

/-! # After removing the denominator the determinant remains nonzero at each site -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Cleared
open Polynomial Poles Residue
open scoped Classical

open TwoTwentyEight (Site weight_dvd)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R Z : Plane K}
    {f M B D E : K[X]} {J z r ε : K} {s : Finset K} {i j k n : ℕ}

structure Expansion (P Q : Plane K) (s : Finset K) (M B D E : K[X]) (J : K) : Prop where
  quotient : ∃ Z, Clearing P Q Z s (7*s.card) ∧
    coeffX Z 5 = nodes s^4*B ∧ coeffX Z 6 = nodes s^2*D ∧ coeffX Z 7 = E
  first : B.natDegree ≤ 3*s.card-6
  second : D.natDegree ≤ 5*s.card-6
  third : E.natDegree ≤ 7*s.card-6
  det : 4*s.card+(B*E-D*D).natDegree ≤ 2*(7*s.card)-24
  read : ∀ z ∈ s, Reading ((derivative (nodes s)).eval z) (M.eval z) J
    (B.eval z) (D.eval z) (E.eval z)

omit [CharZero K] [IsAlgClosed K] in
theorem degree_of (h : (nodes s^k*B).natDegree ≤ n) : B.natDegree ≤ n-k*s.card := by
  by_cases hb : B = 0
  · simp [hb]
  rw [natDegree_mul ((nodes_monic s).pow _).ne_zero hb,natDegree_pow,nodes_degree] at h
  omega

theorem Sites.expansion (h : Sites P Q R f J s M) (hp : Bound (axis 0) P 8)
    (hq : Bound (axis 0) Q 12) : ∃ B D E, Expansion P Q s M B D E J := by
  obtain ⟨Z,c⟩ := h.clear rfl
  obtain ⟨B,hB⟩ := c.dvd h (i := 5) (k := 4) (by decide)
  obtain ⟨D,hD⟩ := c.dvd h (i := 6) (k := 2) (by decide)
  let E := coeffX Z 7
  have hr (z : K) (hz : z ∈ s) :
      Reading ((derivative (nodes s)).eval z) (M.eval z) J (B.eval z) (D.eval z) (E.eval z) :=
    c.read h hB hD rfl hz
  have hn : B*E-D*D ≠ 0 := by
    have hz : (0:K) ∈ s := by
      by_contra he
      have := h.light _ he
      have := h.leftRoot
      omega
    intro he
    apply (hr 0 hz).det
    rw [← eval_mul,← eval_mul,← eval_sub,he,eval_zero]
  have he : coeffX Z 5*coeffX Z 7 - coeffX Z 6*coeffX Z 6 =
      nodes s^4*(B*E-D*D) := by rw [hB,hD]; unfold E; ring
  obtain ⟨hb,hd,ht,hdet⟩ := c.bounds h hp hq
  rw [he,natDegree_mul ((nodes_monic s).pow 4).ne_zero hn,natDegree_pow,nodes_degree] at hdet
  rw [hB] at hb
  rw [hD] at hd
  refine ⟨B,D,E,⟨Z,c,hB,hD,rfl⟩,?_,?_,ht,hdet,hr⟩
  · exact (degree_of hb).trans (by omega)
  exact (degree_of hd).trans (by omega)

end J2.Seven348.Cleared
