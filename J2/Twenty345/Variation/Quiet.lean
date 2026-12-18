module

public import J2.Twenty345.Variation.Mode

/-! # The exceptional mode annihilates all quadratic tests -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

open TwoFiftyFive.Triple ClockReduction
variable {ι K : Type*} [Field K] {s : Finset ι} {x y : ι → K} {m : ι → ℕ}
    {A B F H L G W : K[X]} {z a b c d : K}

def Quiet (s : Finset ι) (x : ι → K) (A B : K[X]) : Prop :=
  ∀ p : K[X], p.natDegree ≤ 2 →
    ∑ i ∈ s, (act B p).eval (x i)*A.eval (x i) = 0

theorem quiet_of_pow (he : ∀ j ≤ 2, ∑ i ∈ s, (act B (X^j)).eval (x i)*A.eval (x i) = 0) :
    Quiet s x A B := by
  intro p hp
  let r := Finset.range 3
  have hh : act B p = ∑ j ∈ r, C (p.coeff j)*act B (X^j) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree < 3)]
    unfold act r
    rw [map_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [derivative_C_mul]
    ring
  simp only [hh,eval_finsetSum,eval_mul,eval_C,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  rw [← Finset.mul_sum,he j (by have := Finset.mem_range.mp hj;omega),mul_zero]

def mute (s : Finset ι) (x : ι → K) (m : ι → ℕ) (A : K[X]) :=
  let q := part s x m
  Quiet (fibre s m 3) x (A*q 1*q 0) (high (q 3) (q 1) (q 0))

section
variable [CharZero K] [IsAlgClosed K] {P Q R : Plane K} {T : ℕ → Plane K}
    {J u v : K} {f U : K[X]} {S : Finset K} {M : K → ℕ} {α k : K → K}
open Poles Minors

omit [CharZero K] [IsAlgClosed K] in
theorem constant (w : K → K) (hh : InitialMoments S w 3)
    (a : K) {j : ℕ} (hj : j ≤ 2) :
    ∑ z ∈ S, (act (C a) (X^j)).eval z*w z = 0 := by
  cases j with
  | zero => simp [act]
  | succ j =>
    have he := congrArg (fun t => 3*a*(↑(j+1:ℕ):K)*t) (hh j (by omega))
    rw [Finset.mul_sum,mul_zero] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro z hz
    simp [act,derivative_pow];ring

theorem quiet (h : Input P Q R f J) (g : Link f S M u c A U v)
    (h₀ : Spots P Q f J α k) (ht : Moments P Q T)
    (ha : ∀ z ∈ group f 3, A.eval z = first f k z*(derivative (nodes (group f 3))).eval z)
    (hp : 5*coeffX P 1 = 2*f*(5*f*derivative B-3*derivative f*B))
    (he : B = C a+C b*high (part S id M 3) (part S id M 1) (part S id M 0))
    (hb : b ≠ 0) : mute S id M A := by
  apply quiet_of_pow
  intro j hj
  have hs := silent h h₀ ht hp j (by omega)
  have hc := constant _ (h.initial h₀ ht) a hj
  apply mul_left_cancel₀ (mul_ne_zero (show (7:K) ≠ 0 by norm_num) hb)
  rw [mul_zero,← show u*( (∑ z ∈ group f 3, (act B (X^j)).eval z*first f k z) -
      ∑ z ∈ group f 3, (act (C a) (X^j)).eval z*first f k z) = 0 by rw [hs,hc];ring,
    g.roots,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [act,he,id_eq,eval_mul,ha z hz,derivative_add,derivative_C_mul,derivative_C,
    eval_add,eval_C,eval_zero,eval_ofNat]
  rw [← g.product g.shape hz]
  ring
end

end J2.Twenty345.Variation
