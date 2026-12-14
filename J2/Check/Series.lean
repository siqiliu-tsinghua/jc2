module

public import J2.Check.Jet
public import J2.Check.Labels
public import J2.Check.Block

/-! # Sparse coefficient formulas for polynomial differential equations -/

@[expose] public section
namespace J2.Check

open Polynomial

abbrev Series := ℕ → Sum

def atom (i : ℕ) : Sum := [(label i,1)]
def scaleSum (n : ℤ) (v : Sum) : Sum := times (1,n) v
def minus (u v : Sum) := add u (scaleSum (-1) v)

namespace Series

def slots (l d : ℕ) : Series := fun i => if i ≤ d then atom (l+i) else []
def ofBook (db : Book) (l d : ℕ) : Series :=
  fun i => if i ≤ d then (lookup (label (l+i)) db).2 else []
def scalar (n : ℤ) (s : Series) : Series := fun i => scaleSum n (s i)
def const (n : ℤ) : Series := fun i => if i = 0 then [(1,n)] else []
def var : Series := fun i => if 1 = i then [(1,1)] else []
def plus (s t : Series) : Series := fun i => add (s i) (t i)
def diff (s t : Series) : Series := fun i => minus (s i) (t i)
def deriv (s : Series) : Series := fun i => scaleSum (i+1) (s (i+1))
def prod (s t : Series) : Series :=
  fun i => foldSums ((List.range (i+1)).map fun j => mul (s j) (t (i-j)))
def sample (s : Series) (d x : ℕ) : Sum :=
  foldSums ((List.range (d+1)).map fun j => scaleSum ((x:ℤ)^j) (s j))

end Series

variable {K : Type*} [Field K] {σ : ℕ → K} {s t : Series} {f g : Polynomial K}
    {l d : ℕ} {db : Book}

theorem eval_atom (v : ℕ → K) {i : ℕ} (hi : i < 512) :
    eval (fun x => v (decode x)) (atom i) = v i := by
  simp [atom,eval,value_label v hi]

theorem eval_scaleSum (σ : ℕ → K) (n : ℤ) (u : Sum) :
    eval σ (scaleSum n u) = (n:K)*eval σ u := by
  rw [scaleSum,eval_times,value_one,mul_one]

theorem eval_minus (σ : ℕ → K) (u v : Sum) :
    eval σ (minus u v) = eval σ u - eval σ v := by
  rw [minus,eval_add,eval_scaleSum]
  simp [sub_eq_add_neg]

def ModelsCoeffs (σ : ℕ → K) (s : Series) (f : Polynomial K) := ∀ i, eval σ (s i) = f.coeff i

theorem ModelsCoeffs.slots (hd : f.natDegree ≤ d)
    (h : ∀ i ≤ d, value σ (label (l+i)) = f.coeff i) : ModelsCoeffs σ (.slots l d) f := by
  intro i
  rw [Series.slots]
  split
  next hi => simp [atom,eval,h i hi]
  next hi => rw [coeff_eq_zero_of_natDegree_lt (by omega)]; rfl

theorem Holds.unit_lookup (h : Holds σ db) (hd : db.all (fun b => b.2.1 == 1) = true)
    (x : ℕ) : eval σ (Check.lookup x db).2 = value σ x := by
  rw [h.lookup]
  suffices (Check.lookup x db).1 = 1 by rw [this,Nat.cast_one,one_mul]
  clear h
  induction db with
  | nil => rfl
  | cons f db ih =>
    obtain ⟨y,e,t⟩ := f
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at hd
    rw [Check.lookup]
    split
    · exact hd.1
    exact ih hd.2

theorem ModelsCoeffs.book (h : ModelsCoeffs σ (.slots l d) f)
    (hb : Holds σ db) (hd : db.all (fun b => b.2.1 == 1) = true) :
    ModelsCoeffs σ (.ofBook db l d) f := by
  intro i
  rw [← h,Series.ofBook,Series.slots]
  split
  · rw [hb.unit_lookup hd]; simp [atom,eval]
  rfl

theorem ModelsCoeffs.const (σ : ℕ → K) (n : ℤ) : ModelsCoeffs σ (.const n) (C (n:K)) := by
  intro i
  rw [Series.const,coeff_C]
  split <;> simp [eval,value_one]

theorem ModelsCoeffs.var (σ : ℕ → K) : ModelsCoeffs σ .var X := by
  intro i
  rw [Series.var,coeff_X]
  split <;> simp [eval,value_one]

theorem ModelsCoeffs.scalar (h : ModelsCoeffs σ s f) (n : ℤ) :
    ModelsCoeffs σ (.scalar n s) (C (n:K)*f) := by
  intro i
  rw [Series.scalar,eval_scaleSum,h,coeff_C_mul]

theorem ModelsCoeffs.plus (h : ModelsCoeffs σ s f) (k : ModelsCoeffs σ t g) :
    ModelsCoeffs σ (.plus s t) (f+g) := by
  intro i
  rw [Series.plus,eval_add,h,k,coeff_add]

theorem ModelsCoeffs.diff (h : ModelsCoeffs σ s f) (k : ModelsCoeffs σ t g) :
    ModelsCoeffs σ (.diff s t) (f-g) := by
  intro i
  rw [Series.diff,eval_minus,h,k,coeff_sub]

theorem ModelsCoeffs.deriv (h : ModelsCoeffs σ s f) :
    ModelsCoeffs σ (.deriv s) (derivative f) := by
  intro i
  rw [Series.deriv,eval_scaleSum,h,coeff_derivative,mul_comm]
  push_cast
  rfl

theorem ModelsCoeffs.prod (h : ModelsCoeffs σ s f) (k : ModelsCoeffs σ t g) :
    ModelsCoeffs σ (.prod s t) (f*g) := by
  intro i
  rw [Series.prod,eval_range,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j l => f.coeff j*g.coeff l)]
  exact Finset.sum_congr rfl fun j _ => by rw [eval_mul,h,k]

theorem ModelsCoeffs.sample (h : ModelsCoeffs σ s f) (x : ℕ) (hd : f.natDegree ≤ d) :
    eval σ (Series.sample s d x) = f.eval (x:K) := by
  rw [Series.sample,eval_range]
  conv_rhs => arg 2; rw [as_sum_range_C_mul_X_pow' f (Nat.lt_succ_of_le hd)]
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_scaleSum,h,Polynomial.eval_mul,eval_C,eval_pow,eval_X,mul_comm]
  push_cast
  rfl

theorem ModelsCoeffs.rows (h : ModelsCoeffs σ s f) {a b : ℕ}
    (hz : ∀ i, a ≤ i → i ≤ b → f.coeff i = 0) :
    Zeroes σ ((List.range (b+1-a)).map fun j => s (a+j)) := by
  intro u hu
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
  have := List.mem_range.mp hj
  rw [h,hz _ (by omega) (by omega)]

theorem ModelsCoeffs.vanish {xs : List ℕ} (h : ModelsCoeffs σ (.slots l d) f)
    (hb : Holds σ db) (hz : ∀ i ∈ xs, value σ i = 0)
    (he : (List.range (d+1)).all (fun i => clears db xs (label (l+i))) = true) :
    f = 0 := by
  ext i
  rw [← h,Series.slots,coeff_zero]
  split
  next hi =>
    have hx := hb.clears hz (List.all_eq_true.mp he i (List.mem_range.mpr (by omega)))
    simp [atom,eval,hx]
  rfl

end J2.Check
