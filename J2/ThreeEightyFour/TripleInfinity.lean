module

public import Mathlib.FieldTheory.RatFunc.Degree
public import J2.ThreeEightyFour.TripleBinary

/-! # Contact at infinity detected on the coefficients of a polynomial -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial

variable {K : Type*} [Field K]
    {x y : RatFunc K} {m n : ℤ}

/-- The zero function satisfies every upper bound, including negative ones. -/
def Upper (x : RatFunc K) (d : ℤ) := x ≠ 0 → x.intDegree ≤ d

namespace Upper

theorem zero : Upper (0 : RatFunc K) m := fun h => (h rfl).elim

theorem of_le (h : x.intDegree ≤ m) : Upper x m := fun _ => h

theorem mono (h : Upper x m) (he : m ≤ n) : Upper x n := fun hx => (h hx).trans he

theorem mul (h : Upper x m) (g : Upper y n) : Upper (x*y) (m+n) := by
  intro hp
  have hx := left_ne_zero_of_mul hp
  have hy := right_ne_zero_of_mul hp
  rw [RatFunc.intDegree_mul hx hy]
  exact add_le_add (h hx) (g hy)

theorem mul_left (h : Upper x m) (g : Upper y 0) : Upper (x*y) m := by
  simpa using h.mul g

theorem mul_right (h : Upper x 0) (g : Upper y m) : Upper (x*y) m := by
  simpa using h.mul g

theorem add (h : Upper x m) (g : Upper y m) : Upper (x+y) m := by
  by_cases hx : x = 0
  · simpa [hx] using g
  by_cases hy : y = 0
  · simpa [hy] using h
  exact fun hn => (RatFunc.intDegree_add_le hy hn).trans (max_le (h hx) (g hy))

theorem neg (h : Upper x m) : Upper (-x) m := by
  intro hn
  rw [RatFunc.intDegree_neg]
  exact h (neg_ne_zero.mp hn)

theorem sub (h : Upper x m) (g : Upper y m) : Upper (x-y) m := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem pow (h : Upper x 0) (i : ℕ) : Upper (x^i) 0 := by
  induction i with
  | zero => exact of_le (by simp)
  | succ i ih => rw [pow_succ]; exact ih.mul_left h

theorem const (a : K) : Upper (RatFunc.C a) 0 := of_le (RatFunc.intDegree_C _).le

theorem kill {a : K} (h : Upper (RatFunc.C a) (-1)) : a = 0 := by
  by_contra hn
  have he := h ((_root_.map_ne_zero RatFunc.C).mpr hn)
  rw [RatFunc.intDegree_C] at he
  omega

theorem eval (h : Upper x 0) (p : K[X]) : Upper (eval₂RingHom RatFunc.C x p) 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    simpa using (const a).mul_left (h.pow i)

end Upper

theorem pull_coefficient (hx : x ≠ 0) (hd : x.intDegree = -1) (p : K[X])
    {i : ℕ} (h : Upper (eval₂RingHom RatFunc.C x p) (-(i:ℤ))) :
    ∀ j < i, p.coeff j = 0 := by
  induction i generalizing p with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ i ih =>
    let φ := eval₂RingHom RatFunc.C x
    have he : φ p = x*φ p.divX+RatFunc.C (p.coeff 0) := by
      conv_lhs => rw [← X_mul_divX_add p]
      rw [map_add,map_mul]
      simp [φ]
    have hh : Upper (RatFunc.C (p.coeff 0)) (-1) := by
      have hu := Upper.of_le hd.le
      have hv : Upper (φ p.divX) 0 := (hu.mono (by decide : (-1:ℤ) ≤ 0)).eval _
      rw [show RatFunc.C (p.coeff 0) = φ p-x*φ p.divX by rw [he];ring]
      exact (h.mono (by omega)).sub (hu.mul_left hv)
    have hz := hh.kill
    rw [hz,map_zero,add_zero] at he
    have hr : Upper (φ p.divX) (-(i:ℤ)) := by
      intro hn
      change Upper (φ p) _ at h
      rw [he] at h
      have ht := h (mul_ne_zero hx hn)
      rw [RatFunc.intDegree_mul hx hn,hd] at ht
      omega
    rintro (_|j) hj
    · exact hz
    rw [← coeff_divX]
    exact ih _ hr j (by omega)

theorem close_product {x y a b : RatFunc K} (hx : Upper x 0) (hb : Upper b 0)
    (ha : Upper (x-a) m) (hy : Upper (y-b) m) :
    Upper (x*y-a*b) m := by
  rw [show x*y-a*b = x*(y-b)+(x-a)*b by ring]
  exact (hx.mul_right hy).add (ha.mul_left hb)

theorem close_power (hx : Upper x 0) (hy : Upper y 0) (he : Upper (x-y) m) (i : ℕ) :
    Upper (x^i-y^i) m := by
  induction i with
  | zero => rw [pow_zero,pow_zero,sub_self];exact Upper.zero
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact close_product (hx.pow i) hy ih he

theorem upper_binary (hx : Upper x 0) (hy : Upper y 0) (i : ℕ) (p : ℕ → K) :
    Upper (binary RatFunc.C i p x y) 0 := by
  induction i generalizing p with
  | zero => rw [binary_zero];exact Upper.const _
  | succ i ih =>
    rw [binary_succ]
    exact ((Upper.const _).mul_left (hx.pow _)).add (hy.mul_left (ih _))

theorem close_binary {a b : RatFunc K} (hx : Upper x 0) (hy : Upper y 0)
    (ha : Upper a 0) (hb : Upper b 0) (hu : Upper (x-a) m) (hv : Upper (y-b) m)
    (i : ℕ) (p : ℕ → K) :
    Upper (binary RatFunc.C i p x y - binary RatFunc.C i p a b) m := by
  induction i generalizing p with
  | zero => rw [binary_zero,binary_zero,sub_self];exact Upper.zero
  | succ i ih =>
    rw [binary_succ,binary_succ,add_sub_add_comm,← mul_sub]
    exact ((Upper.const _).mul_right (close_power hx ha hu _)).add
      (close_product hy (upper_binary ha hb i _) hv (ih _))

end J2.ThreeEightyFour.TripleColumn
