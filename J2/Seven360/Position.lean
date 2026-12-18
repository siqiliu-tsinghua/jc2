module

public import J2.Seven360.Primitive

/-! # Reciprocal bound and local equations for the fifth row -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

open Seven348 Seven348.Cleared Seven348.Triple

section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R Z : Plane K}
    {f M B D E : K[X]} {J z r ε : K} {s : Finset K} {i j k n : ℕ}

open Moment

theorem bounds (c : Clearing P Q Z s n) (h : Sites 24 P Q f J s M)
    (hp : Box P 8 48) (hq : Box Q 12 72) :
    (coeffX Z 5).natDegree ≤ n-6 ∧ (coeffX Z 6).natDegree ≤ n-6 ∧
    (coeffX Z 7).natDegree ≤ n-6 ∧
    (coeffX Z 5*coeffX Z 7 - coeffX Z 6*coeffX Z 6).natDegree ≤ 2*n-24 := by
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
  have ho := hp.turn_top h.monic_zero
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

end

open TwoTwentyEight DoubleSeven
open Residue hiding line

variable {K : Type*} [Field K] {P Q Z S : Plane K} {T M L D E G H F U V A B a b : K[X]}
    {c d j e g h z w u m J ε : K} {s : Finset K} {n i k : ℕ}

open Check OneSixtyEight.Seven

variable [CharZero K]

theorem position [IsAlgClosed K] (h₀ : (0:K) ∈ s)
    (q : Sites 24 P Q T J s M) (t : Cleared.Clearing P Q Z s n)
    (hz : z ∈ s) (p : Window z (nodes s) ε g h)
    (hd : coeffX P 1 = nodes s^12*M*D) (hb : coeffX Z 5 = nodes s^4*B) :
    Position M D B z ε g h J := by
  have he := p.unit
  have hn := q.unit z hz
  have site := (show Grid P Q Z s from ⟨t.box.left,t.relation⟩).site q hz p.simple.symm
  obtain ⟨d,σ,r⟩ := site.normalize
  obtain ⟨u,w,a,b,c,hr⟩ := motion t hz p site
  obtain ⟨hM,hD⟩ := initial h₀ q t hd
  have hl := highlights p site hM hD hb c
  refine ⟨ε^2*d,σ,mul_ne_zero (pow_ne_zero _ he) r.dn,r.frame,r.same,?_,?_,?_,_,_,_,_,
    dynamics hr hl he ?_⟩
  · rw [← r.constant]; ring
  · have ht := r.mother 1 12 rfl
    rw [Cleared.lead hz (show coeffX P 1 = nodes s^12*(M*D) by rw [hd,mul_assoc]),
      p.simple,Polynomial.eval_mul,pow_one] at ht
    change ε^12*(M.eval z*D.eval z) = _*d*value σ 71 at ht
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 12 he) hn)
    linear_combination ht
  · have ht := r.quotient 5 4 rfl
    rw [entry_scale,Cleared.lead hz hb,p.simple] at ht
    change (ε^7)⁻¹ * (ε^4*B.eval z) = ε^7*M.eval z*d^5*value σ 263 at ht
    field_simp at ht
    rw [r.same]
    linear_combination ht
  rw [line_entry (d := 14) site.z (i := 0) (j := 6) (k := 4) rfl,r.quotient 4 6 rfl]
  change ε*(ε^7*M.eval z*d^4*value σ 257) = _
  ring

end J2.Seven360
