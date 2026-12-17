module

public import J2.TripleSeven.Scale
public import J2.GD.Positive.Character

/-! # The eight coefficients of the Gelfand–Dickey identity on each first face -/

@[expose] public section
noncomputable section
namespace J2.TripleSeven
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {a t b c d J D E : K} {e r s : ℕ}

theorem Shape.blank {j : ℕ} (g : Shape P e d)
    (h : e < j ∨ j%2 ≠ e%2 ∨ j < e/5) : entry P 0 j = 0 := by
  rcases h with h|h|h
  · exact entry_zero g.degree (by omega)
  · by_contra hn
    have hh := g.parity _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [idx_left,idx_right,zero_add] at hh
    exact h hh
  · have hb : border (subst (x K) (trim d) P) = border P := by simp [border_subst,trim]
    rw [entry,← border_coeff,← hb,border_coeff]
    by_contra hn
    have ht := g.reg _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at ht
    omega

theorem Table.clock (g : Table r s P Q c d t D E J) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), ((s:K)*j - r*((n-j:ℕ):K))*entry P 0 j*entry Q 0 (n-j)) =
      if n = 3 then -J else 0 := by
  have hv := congrArg border g.source
  rw [border_localJac] at hv
  have he : GD.theta s r (border P) (border Q) = C (-J)*X^3 := by
    unfold GD.theta GD.radial
    simp [motion] at hv
    rw [map_neg]
    linear_combination -X*hv
  have hh := GD.theta_sum s r (border P) (border Q) n
  rw [he,coeff_C_mul_X_pow] at hh
  simpa only [border_coeff,entry] using hh.symm

structure Seven (a b z u v w l m J : K) : Prop where
  e1 : 14*u - 24*a = 0
  e2 : 28*v - 10*a*u - 48*b = 0
  e3 : 42*w + 4*a*v - 34*b*u - 72*z = 0
  e4 : 56*l + 18*a*w - 20*b*v - 58*z*u = 0
  e5 : 70*m + 32*a*l - 6*b*w - 44*z*v = 0
  e6 : 46*a*m + 8*b*l - 30*z*w = 0
  e7 : 22*b*m - 16*z*l = 0
  e8 : 2*z*m = J

set_option maxHeartbeats 2800000 in
set_option linter.unusedSimpArgs false in
theorem MonicPair.seven (g : MonicPair 7 12 P Q c d t D E J) :
    Seven (entry P 0 5) (entry P 0 3) (entry P 0 1)
      (entry Q 0 10) (entry Q 0 8) (entry Q 0 6) (entry Q 0 4) (entry Q 0 2) J := by
  have hp (j : ℕ) (h : 7 < j) : entry P 0 j = 0 := g.left.blank (.inl h)
  have hq (j : ℕ) (h : 12 < j) : entry Q 0 j = 0 := g.right.blank (.inl h)
  have hP0 := g.left.blank (j := 0) (by decide)
  have hP2 := g.left.blank (j := 2) (by decide)
  have hP4 := g.left.blank (j := 4) (by decide)
  have hP6 := g.left.blank (j := 6) (by decide)
  have hQ0 := g.right.blank (j := 0) (by decide)
  have hQ1 := g.right.blank (j := 1) (by decide)
  have hQ3 := g.right.blank (j := 3) (by decide)
  have hQ5 := g.right.blank (j := 5) (by decide)
  have hQ7 := g.right.blank (j := 7) (by decide)
  have hQ9 := g.right.blank (j := 9) (by decide)
  have hQ11 := g.right.blank (j := 11) (by decide)
  constructor
  · have he := g.clock 17
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hP6,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11] at he
    linear_combination he
  · have he := g.clock 15
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hP6,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11] at he
    linear_combination he
  · have he := g.clock 13
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hP6,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11] at he
    linear_combination he
  · have he := g.clock 11
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hP6,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11] at he
    linear_combination he
  · have he := g.clock 9
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hP6,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11] at he
    linear_combination he
  · have he := g.clock 7
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hP6,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11] at he
    linear_combination he
  · have he := g.clock 5
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hP6,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11] at he
    linear_combination he
  · have he := g.clock 3
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hP6,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11] at he
    linear_combination he

structure Five (a b u v w l m n J : K) : Prop where
  e1 : 10*u - 28*a = 0
  e2 : 20*v - 18*a*u - 56*b = 0
  e3 : 30*w - 8*a*v - 46*b*u = 0
  e4 : 40*l + 2*a*w - 36*b*v = 0
  e5 : 50*m + 12*a*l - 26*b*w = 0
  e6 : 60*n + 22*a*m - 16*b*l = 0
  e7 : 32*a*n - 6*b*m = 0
  e8 : 4*b*n = -J

set_option maxHeartbeats 2800000 in
set_option linter.unusedSimpArgs false in
theorem MonicPair.five (g : MonicPair 5 14 P Q c d t D E J) :
    Five (entry P 0 3) (entry P 0 1)
      (entry Q 0 12) (entry Q 0 10) (entry Q 0 8) (entry Q 0 6) (entry Q 0 4) (entry Q 0 2) J := by
  have hp (j : ℕ) (h : 5 < j) : entry P 0 j = 0 := g.left.blank (.inl h)
  have hq (j : ℕ) (h : 14 < j) : entry Q 0 j = 0 := g.right.blank (.inl h)
  have hP0 := g.left.blank (j := 0) (by decide)
  have hP2 := g.left.blank (j := 2) (by decide)
  have hP4 := g.left.blank (j := 4) (by decide)
  have hQ0 := g.right.blank (j := 0) (by decide)
  have hQ1 := g.right.blank (j := 1) (by decide)
  have hQ3 := g.right.blank (j := 3) (by decide)
  have hQ5 := g.right.blank (j := 5) (by decide)
  have hQ7 := g.right.blank (j := 7) (by decide)
  have hQ9 := g.right.blank (j := 9) (by decide)
  have hQ11 := g.right.blank (j := 11) (by decide)
  have hQ13 := g.right.blank (j := 13) (by decide)
  constructor
  · have he := g.clock 17
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11,hQ13] at he
    linear_combination he
  · have he := g.clock 15
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11,hQ13] at he
    linear_combination he
  · have he := g.clock 13
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11,hQ13] at he
    linear_combination he
  · have he := g.clock 11
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11,hQ13] at he
    linear_combination he
  · have he := g.clock 9
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11,hQ13] at he
    linear_combination he
  · have he := g.clock 7
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11,hQ13] at he
    linear_combination he
  · have he := g.clock 5
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11,hQ13] at he
    linear_combination he
  · have he := g.clock 3
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,hP0,hP2,hP4,hQ0,hQ1,hQ3,hQ5,hQ7,hQ9,hQ11,hQ13] at he
    linear_combination he

end J2.TripleSeven
