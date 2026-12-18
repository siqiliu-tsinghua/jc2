module

public import J2.Eight351.Interpolate

/-! # Finite linear tests of the cubic clock equation -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Cert
open Eightfold.Mother TripleClock

variable {K : Type*} [Field K] {σ : ℕ → K}
  {M R F G : K[X]} {z w d : K} {m n j k : ℕ}

def weighted (w : ℕ → K) (f : K[X]) : K :=
  ∑ i ∈ Finset.range 16, w i * f.coeff i

theorem weighted_sum {ι : Type*} (w : ℕ → K) (s : Finset ι) (f : ι → K[X]) :
    weighted w (∑ i ∈ s, f i) = ∑ i ∈ s, weighted w (f i) := by
  simp only [weighted,finsetSum_coeff,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem weighted_sub (w : ℕ → K) (F G : K[X]) :
    weighted w (F-G) = weighted w F-weighted w G := by
  simp [weighted,mul_sub,Finset.sum_sub_distrib]

theorem weighted_add (w : ℕ → K) (F G : K[X]) :
    weighted w (F+G) = weighted w F+weighted w G := by
  simp [weighted,mul_add,Finset.sum_add_distrib]

theorem weighted_atom (w : ℕ → K) (d : K) (hj : j < 16) :
    weighted w (C d*X^j) = w j*d := by
  simp [weighted,hj]

theorem dx (a : K) (j : ℕ) : X*derivative (C a*X^j) = C a*C (j:K)*X^j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [derivative_C_mul_X_pow,map_mul,Nat.add_sub_cancel,pow_succ]
    ring

theorem clock_atom (z w a b : K) (j k : ℕ) :
    clockOp (cubic z w) (C a*X^j) (C b*X^k) =
      C ((39-j-3*k)*a*b)*X^(j+k+2) -
      C ((26-j-3*k)*(z+w)*a*b)*X^(j+k+1) +
      C ((13-j-3*k)*(z*w)*a*b)*X^(j+k) := by
  have hh : derivative (cubic z w) = 3*X^2-2*(C z+C w)*X+C z*C w := by
    simp only [cubic,derivative_mul,derivative_X,derivative_X_sub_C]
    ring
  have hv : cubic z w = (X-C z)*(X-C w)*X := by rw [cubic]; ring
  rw [clockOp,hh,hv,mul_assoc ((X-C z)*(X-C w)) X (derivative _),dx,
    mul_assoc ((X-C z)*(X-C w)) X (C a*X^j)]
  rw [show 3*((X-C z)*(X-C w)*(X*(C a*X^j)))*derivative (C b*X^k) =
      3*((X-C z)*(X-C w)*(C a*X^j))*(X*derivative (C b*X^k)) by ring,dx]
  simp only [map_mul,map_sub,map_add,map_ofNat,map_natCast,pow_add]
  ring

def relation (z w : Form) (p q u : ℕ → Form) (m n : ℕ) : Form :=
  Form.total (fun j => Form.total (fun k =>
    let c := fun (i : ℤ) => Form.num (i-j-3*k)
    (u (j+k+2)*c 39-u (j+k+1)*c 26*(z+w)+u (j+k)*c 13*(z*w))*p j*q k) n) m

theorem relation_ok {p q u : ℕ → Form} {A B : Form} (hl : m+n ≤ 15)
    (hu : Form.eval σ (u 0) = 0)
    (h : clockOp (cubic (Form.eval σ A) (Form.eval σ B)) (poly σ m p) (poly σ n q) = C d) :
    Form.eval σ (relation A B p q u m n) = 0 := by
  let L : ℕ → K := fun j => Form.eval σ (u j)
  have hw : weighted L (C d) = 0 := by
    simpa only [pow_zero,mul_one,show L 0 = 0 from hu,zero_mul] using
      weighted_atom L d (by decide : 0 < 16)
  rw [← h] at hw
  have hg (U : K[X]) : clockOp U (poly σ m p) (poly σ n q) =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range n,
        clockOp U (C (Form.eval σ (p j))*X^j) (C (Form.eval σ (q k))*X^k) := by
    simp only [clockOp,poly,map_sum,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  rw [hg,weighted_sum] at hw
  simp only [relation,Form.eval_total]
  refine Eq.trans (Finset.sum_congr rfl (fun j hj => ?_)) hw
  rw [weighted_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hj hk
  rw [clock_atom,weighted_add,weighted_sub,weighted_atom _ _ (by omega),
    weighted_atom _ _ (by omega),weighted_atom _ _ (by omega)]
  simp only [Form.eval_mul,Form.eval_add,Form.eval_sub,Form.eval_num,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_ofNat,L]
  ring

end Cert

end J2.Eight351
