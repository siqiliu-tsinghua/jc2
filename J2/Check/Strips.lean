module

public import J2.Check.BoxSpan
import Mathlib.Algebra.Polynomial.Roots

/-! # Polynomial tables with coefficients in a single parameter

The first coordinate is a fixed scalar. The second ranges freely in the
field. Each column of a table encodes one coefficient in base 64.
-/

@[expose] public section
noncomputable section
namespace J2.Check.Box

open Polynomial

variable {K : Type*} [Field K] {k a b : K} {p n m : ℕ} {s : Size}
  {f g d h : Form} {A B : K[X]}

def sample (k x : K) : Env K := ⟨k,x,0,0⟩

def Reads (k : K) (f : Form) (A : K[X]) : Prop := ∀ x, Form.eval (sample k x) f = A.eval x

theorem Reads.add (hf : Reads k f A) (hg : Reads k g B) : Reads k (f+g) (A+B) :=
  fun x => by rw [Form.eval_add,hf x,hg x,Polynomial.eval_add]

theorem Reads.mul (hf : Reads k f A) (hg : Reads k g B) : Reads k (f*g) (A*B) :=
  fun x => by rw [Form.eval_mul,hf x,hg x,Polynomial.eval_mul]

theorem Reads.sub (hf : Reads k f A) (hg : Reads k g B) : Reads k (f-g) (A-B) :=
  fun x => by rw [Form.eval_sub,hf x,hg x,eval_sub]

theorem Reads.nat (k : K) (i : ℕ) : Reads k (.int i) (i:K[X]) := by
  intro x
  rw [Form.eval_int,Int.cast_natCast,eval_natCast]

theorem Reads.var (k : K) : Reads k .snd X := fun x => by rw [Form.eval_snd,eval_X]; rfl

theorem Reads.param (k : K) : Reads k .fst (C k) := fun x => by rw [Form.eval_fst,eval_C]; rfl

theorem Reads.zero (k : K) : Reads k 0 0 := fun x => by rw [Form.eval_ofNat,Nat.cast_zero,eval_zero]

theorem series_at (e : Env K) (k : K) (h : e.x = k) (n i : ℕ) :
    Form.eval e (Form.series n i) = Form.eval (sample k 0) (Form.series n i) := by
  induction n generalizing i with
  | zero => rw [Form.series,Form.eval_ofNat,Form.eval_ofNat]
  | succ n ih =>
    rw [Form.series,Form.eval_add,Form.eval_add,Form.eval_int,Form.eval_int,
      Form.eval_mul,Form.eval_mul,Form.eval_fst,Form.eval_fst,h,ih]
    rfl

def scalar (k : K) (n i : ℕ) := Form.eval (sample k 0) (Form.series n i)

theorem Reads.series (k : K) (n i : ℕ) : Reads k (Form.series n i) (C (scalar k n i)) := by
  intro x
  rw [eval_C]
  exact series_at _ _ rfl _ _

theorem Reads.of_series {e : Env K} {i : ℕ} (hv : e.x = k)
    (he : Form.eval e (Form.series n i) = a) : Reads k (Form.series n i) (C a) := by
  have hs : scalar k n i = a := (series_at e k hv n i).symm.trans he
  rw [← hs]
  exact Reads.series k n i

def tape (n : ℕ) : List ℕ → Form
  | [] => 0
  | i::l => Form.series n i + .snd*tape n l

def poly (k : K) (n : ℕ) : List ℕ → K[X]
  | [] => 0
  | i::l => C (scalar k n i)+X*poly k n l

theorem Reads.table (k : K) (n : ℕ) (l : List ℕ) : Reads k (tape n l) (poly k n l) := by
  induction l with
  | nil => exact Reads.zero k
  | cons i l ih => exact (Reads.series k n i).add ((Reads.var k).mul ih)

theorem poly_coeff (k : K) (n : ℕ) (l : List ℕ) (j : ℕ) :
    (poly k n l).coeff j = scalar k n (l[j]?.getD 0) := by
  induction l generalizing j with
  | nil =>
    simp only [poly,coeff_zero,List.getElem?_nil,Option.getD_none,scalar]
    induction n with
    | zero => rw [Form.series,Form.eval_ofNat,Nat.cast_zero]
    | succ n ih =>
      rw [Form.series,Form.eval_add,Form.eval_mul,Form.eval_int]
      simp [← ih]
  | cons i l ih =>
    cases j with
    | zero => simp [poly,coeff_add]
    | succ j => simp [poly,coeff_add,ih]

/-- Equality of two output polynomials at every root of a parameter equation. -/
theorem Reads.equal [Infinite K] [CharP K p] (hf : Reads k f A) (hg : Reads k g B)
    (hd : Reads k d 0) (hp : 0 < p) (hq : p ≤ 256)
    (ht : Form.test s p n (f-g-d*h) = true) : A = B := by
  apply Polynomial.funext
  intro x
  have hx := Form.verified (sample k x) hp hq ht
  rwa [Form.eval_sub,Form.eval_sub,Form.eval_mul,hf x,hg x,hd x,eval_zero,
    zero_mul,sub_zero,sub_eq_zero] at hx

@[simp] theorem scalar_zero (k : K) (n : ℕ) : scalar k n 0 = 0 := by
  simpa [poly] using (poly_coeff k n [] 0).symm

@[simp] theorem scalar_one (k : K) (n : ℕ) : scalar k (n+1) 1 = 1 := by
  have hz := scalar_zero k n
  unfold scalar at hz ⊢
  rw [Form.series,Form.eval_add,Form.eval_mul,Form.eval_int]
  norm_num [hz]

theorem poly_degree (k : K) {l : List ℕ} (hl : l.length ≤ m+1) (n : ℕ) :
    (poly k n l).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [poly_coeff,List.getElem?_eq_none (by omega),Option.getD_none,scalar_zero]

def dtape (n : ℕ) : ℕ → List ℕ → Form
  | _, [] => 0
  | j, i::l => .int j*Form.series n i+.snd*dtape n (j+1) l

theorem Reads.weight (k : K) (n j : ℕ) (l : List ℕ) :
    Reads k (dtape n j l) ((j:K[X])*poly k n l+X*derivative (poly k n l)) := by
  induction l generalizing j with
  | nil => simpa [dtape,poly] using Reads.zero k
  | cons i l ih =>
    have h := ((Reads.nat k j).mul (Reads.series k n i)).add ((Reads.var k).mul (ih (j+1)))
    rw [dtape,poly,derivative_add,derivative_C,derivative_mul,derivative_X]
    convert h using 1
    push_cast
    ring

theorem Reads.diff (k : K) (n : ℕ) (l : List ℕ) :
    Reads k (dtape n 1 l.tail) (derivative (poly k n l)) := by
  cases l with
  | nil => simpa [dtape,poly] using Reads.zero k
  | cons i l => simpa [poly,derivative_mul] using Reads.weight k n 1 l

/-- Extract a single coefficient of a product of two tables. -/
def conv (n : ℕ) (r : List ℕ) : ℕ → List ℕ → Form
  | _, [] => 0
  | 0, i::_ => Form.series n i*Form.series n (r[0]?.getD 0)
  | j+1, i::l => Form.series n i*Form.series n (r[j+1]?.getD 0)+conv n r j l

theorem Reads.convolution (k : K) (n : ℕ) (l r : List ℕ) (j : ℕ) :
    Reads k (conv n r j l) (C ((poly k n l*poly k n r).coeff j)) := by
  induction l generalizing j with
  | nil => simpa [conv,poly] using Reads.zero k
  | cons i l ih =>
    rw [poly,add_mul,coeff_add,coeff_C_mul,poly_coeff,mul_assoc]
    cases j with
    | zero =>
      rw [coeff_X_mul_zero,add_zero,map_mul]
      exact (Reads.series k n i).mul (Reads.series k n _)
    | succ j =>
      rw [coeff_X_mul,map_add,map_mul]
      exact ((Reads.series k n i).mul (Reads.series k n _)).add (ih j)

end J2.Check.Box
