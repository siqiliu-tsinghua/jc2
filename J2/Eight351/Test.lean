module

public import J2.Eight351.Weight

/-! # Interpolation and linear combinations for the two residual degree bounds -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Cert
open Eightfold.Mother TripleClock

variable {K : Type*} [Field K] {σ : ℕ → K}
  {M R F G : K[X]} {z w d : K} {m n j k : ℕ}

abbrev Line := ℕ × ℕ × ℕ × ℕ

def linear (p : Line) : Form :=
  Form.word p.1 + Form.word p.2.1 * Form.input 0 + Form.word p.2.2.1 * Form.input 1 + Form.word p.2.2.2 * Form.input 2

structure Record where
  y : ℕ
  u : ℕ
  v : ℕ
  z : ℕ
  w : ℕ
  k : ℕ
  k₆ : ℕ
  low : List ℕ
  small : List ℕ
  M : List Line
  R : List Line
  large : List Line

def assign (t : K) (r : ℕ → K) : ℕ → K :=
  fun j => (fun i => if i = 0 then t else r (i-1)) (Check.decode j)

theorem parameter (t : K) (r : ℕ → K) :
    Form.eval (assign t r) (Form.word 64) = t := by
  have ht : Form.eval (assign t r) (Form.word 64) =
      Check.value (assign t r) (Check.label 0) := by
    rw [Form.eval,Check.Packed.digits,ite_eq_right (by decide),Check.eval_emit,Check.eval_times,
      Check.Packed.digits,ite_eq_right (by decide),Check.eval_emit,Check.eval_times]
    simp [Check.Packed.digits,Check.eval,Check.value_one]
  rw [ht]
  unfold assign
  rw [Check.value_label (fun i => if i = 0 then t else r (i-1)) (by decide)]
  simp

theorem input (t : K) (r : ℕ → K) (hj : j < 7) :
    Form.eval (assign t r) (Form.input j) = r j := by
  rw [Form.eval]
  unfold assign
  rw [Check.value_label (fun i => if i = 0 then t else r (i-1)) (by omega)]
  simp

namespace Record

def left (b : Record) (i : ℕ) : Form := linear (b.M.getD i (0,0,0,0))
def right (b : Record) (i : ℕ) : Form := linear (b.R.getD i (0,0,0,0))
def light (b : Record) (i : ℕ) : Form := Form.word (b.low.getD i 0)
def testLarge (b : Record) (i : ℕ) : Form :=
  if i < 6 then 0 else linear (b.large.getD (i-6) (0,0,0,0))
def testSmall (b : Record) (i : ℕ) : Form :=
  if i = 0 then 0 else Form.word (b.small.getD (i-1) 0)

def parameters (b : Record) : Bool :=
  let t : Form := Form.word 64
  let y : Form := Form.word b.y
  let u : Form := Form.word b.u
  let v : Form := Form.word b.v
  let k : Form := Form.word b.k
  (Form.word b.y-(1+t*t)).test &&
  (Form.word b.u-(1-t*t-12*t)).test &&
  (Form.word b.v-(6-6*t*t+2*t)).test &&
  (Form.word b.z-y*y).test &&
  (Form.word b.w+u*u).test &&
  (Form.word b.k-y*u*v).test &&
  (Form.word b.k₆-k.power 6).test

def point (b : Record) (x m p : Form) (i : ℕ) : Bool :=
  let z : Form := Form.word b.z
  let w : Form := Form.word b.w
  let a : Form := Form.input i
  let e := 3*x*x - 2*(z+w)*x + z*w
  let l := 3*x-z-w
  let h : Form := Form.word b.k₆
  let k : Form := Form.word b.k
  (sample 3 b.light x-k*k*m).test &&
  (sample 6 b.left x-h*m).test &&
  (sample 6 b.right x-h*p).test &&
  (e*slope 6 b.left x-a*h*m).test &&
  (5*e*slope 6 b.right x+(13*l+6*a)*h*p).test

def sites (b : Record) (j : ℕ) : Bool :=
  let y : Form := Form.word b.y
  let u : Form := Form.word b.u
  let v : Form := Form.word b.v
  let z : Form := Form.word b.z
  let w : Form := Form.word b.w
  let d := Form.num j*v
  b.point z (u.power 3) (d*y) 0 &&
  b.point w (y.power 3) (d*u) 1 &&
  b.point 0 (d*(z-w)) (-u*y) 2

def compact (b : Record) : Bool :=
  let k : Form := Form.word b.k
  (relation (Form.word b.z) (Form.word b.w) b.light Form.input b.testSmall 3 7 -
    k*k*Form.input 0).test

def full (b : Record) : Bool :=
  (relation (Form.word b.z) (Form.word b.w) b.left b.right b.testLarge 6 6 -
    Form.word b.k₆).test

def valid (b : Record) (j : ℕ) : Bool := b.parameters && b.sites j && b.compact && b.full

end Record
end Cert

end J2.Eight351
