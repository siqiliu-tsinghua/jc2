module

public import J2.ThreeEightyFour.QuinticShort

/-! # Pairing a polynomial row with the 46 entries of the odd variation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow Check.Box

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K] [CharZero K]
variable {t u p q r s : K[X]} {n : ℕ} {a d : K}

/- The last coordinate is a formal marker for the 46 columns. -/
namespace Linear
open Fit

def marker (i : ℕ) : Form := .code [(65536*i,1)]
def digits (n : ℕ) : Form := .code [(0,n)]

theorem marker_eval (e : Env K) (i : ℕ) : Form.eval e (marker i) = e.t ^ i := by
  simp [marker,Form.eval,Code.val,Code.digits,show 65536*i/256 = 256*i by omega,
    show 65536*i%256 = 0 by omega,show 256*i%256 = 0 by omega,
    show 65536*i/65536 = i by omega]

theorem digits_eval (e : Env K) (n : ℕ) :
    Form.eval e (digits n) = Code.digits e.x 128 n := by simp [digits,Form.eval,Code.val]

/-- A row expression is a polynomial in the marker. Pair its coefficients
with a given vector to obtain the row's action on that vector. -/
def Acts (f : K[X]) (v : ℕ → K) (w : Form) (a : K) : Prop :=
  ∃ L : K[X], (∀ z, Form.eval (env f z) w = L.eval z) ∧
    ∑ i ∈ Finset.range 46, L.coeff i*v i = a

namespace Acts
variable {v : ℕ → K} {w x : Form} {b : K}

theorem slot (f : K[X]) (v : ℕ → K) (hi : i < 46) :
    Acts f v (marker i) (v i) := by
  refine ⟨X^i,fun z => ?_,?_⟩
  · rw [marker_eval,eval_pow,eval_X]
    rfl
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · rw [coeff_X_pow_self,one_mul]
    · intro j hj hji
      rw [coeff_X_pow,ite_eq_right hji,zero_mul]

theorem zero (f : K[X]) (v : ℕ → K) : Acts f v 0 0 := by
  refine ⟨0,fun z => ?_,by simp⟩
  rw [Form.eval_ofNat,Nat.cast_zero,eval_zero]

theorem add (h : Acts f v w a) (k : Acts f v x b) : Acts f v (w+x) (a+b) := by
  obtain ⟨L,hL,rfl⟩ := h
  obtain ⟨M,hM,rfl⟩ := k
  exact ⟨L+M,fun z => by rw [Form.eval_add,hL,hM,eval_add],
    by simp only [coeff_add,add_mul,Finset.sum_add_distrib]⟩

theorem scale (h : Acts f v w a) (k : ∀ z, Form.eval (env f z) x = b) :
    Acts f v (x*w) (b*a) := by
  obtain ⟨L,hL,rfl⟩ := h
  exact ⟨C b*L,fun z => by rw [Form.eval_mul,k,hL,eval_mul,eval_C],
    by simp only [coeff_C_mul,mul_assoc,Finset.mul_sum]⟩

theorem total {W : ℕ → Form} {V : ℕ → K}
    (h : ∀ i < n, Acts f v (W i) (V i)) :
    Acts f v (.total W n) (∑ i ∈ Finset.range n, V i) := by
  induction n with
  | zero => rw [Form.total,Finset.sum_range_zero]; exact zero _ _
  | succ n ih =>
    rw [Form.total,Finset.sum_range_succ,add_comm]
    exact (h n (by omega)).add (ih (fun i hi => h i (by omega)))

theorem vanish [Infinite K] (h : Acts f v w a) (hz : ∀ z, Form.eval (env f z) w = 0) :
    a = 0 := by
  obtain ⟨L,hL,rfl⟩ := h
  have he : L = 0 := Polynomial.funext fun z => by rw [← hL,hz,eval_zero]
  simp [he]

end Acts
end Linear

end J2.ThreeEightyFour.Quintic
