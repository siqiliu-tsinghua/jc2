module

public import J2.Check.Remainder
public import J2.Check.Rewrite

/-! # Sparse coefficient formulas for a quadratic factor at a single exceptional root -/

@[expose] public section
namespace J2.ThreeNinetyOne.Eleven.QuadCheck

open Check

def fixed (a : Check.Sum) : Series := fun i => if i = 0 then a else []

def limit (s : Series) (d : ℕ) : Series := fun i => if i ≤ d then s i else []

def binom (k : ℕ) : Series := fun i => if i ≤ k then [(1,k.choose i)] else []

def piece (v : Check.Sum) : Series :=
  let X := Series.var
  ((Series.const 1).plus ((fixed [(2,1)]).prod X)).plus ((fixed v).prod (X.pow 2))

def leading (k : ℕ) (v : Check.Sum) : Series :=
  limit ((piece v).prod (binom k)) (k+2)

/-- Balanced products with explicit degree bounds keep the coefficient checks small. -/
def sixth (s : Series) (k : ℕ) : Series :=
  let h₂ := limit (s.prod s) (k+k)
  let h₃ := limit (s.prod h₂) (k+(k+k))
  h₃.prod h₃

/-- Raise the quadratic and the linear factor separately, so intermediate
products never require six copies of the entire polynomial. -/
def separated (k : ℕ) (v : Check.Sum) : Series :=
  (limit (sixth (limit (piece v) 2) 2) 12).prod (binom (k*6))

def D (s : Series) : Series := fun i => scaleSum i (s i)

def first (h : Series) : Series :=
  let X := Series.var
  let L := (Series.const 1).plus X
  (L.prod ((D h).scalar 8)).diff (((Series.const 43).plus (X.scalar 44)).prod h)

def drive (h : Series) (z : ℕ) : Series :=
  let X := Series.var
  let L := (Series.const 1).plus X
  let s := first h
  (L.prod (((D s).scalar 8).diff (s.scalar 48))).diff
    (((X.pow 2).prod ((D h).diff (h.scalar 5))).scalar (2*z))

def center (h t : Series) (z : ℕ) : Check.Sum :=
  let b := ((first h).scalar (-1)).prod t
  let F := (b.pow 2).diff ((Series.var.pow 2).scalar z)
  ((b.prod (F.pow 3)).prod (F.diff (D F))) 5

def low (h T : Series) (i : ℕ) :=
  minus (add (mul (h (i+2)) (T 0)) (mul (h (i+1)) (minus (T 1) (mul (h 1) (T 0))))) (T (i+2))

def high (h t : Series) (i : ℕ) :=
  let p := (D h).prod t
  foldSums ((List.range (i+1)).map fun j => mul (h j) (p (39+(i-j))))

def det (h T t : Series) (i : ℕ) :=
  minus (mul (low h T 0) (high h t i)) (mul (low h T i) (high h t 0))

def system (k z : ℕ) (v : Check.Sum) : List Check.Sum :=
  let h := leading k v
  let T := drive h z
  let t := separated k v
  [center h t z,det h T t 1,det h T t 2]

/-- The sparse rows may be printed with reduced coefficients. Verify each
of them against the coefficient formulas before using the linear combination. -/
def matchesRows : List Check.Sum → List Check.Sum → Bool
  | [], [] => true
  | x::xs, y::ys => modZero 7 (minus x y) && matchesRows xs ys
  | _, _ => false

theorem matchesRows_ok {K : Type*} [Field K] [CharP K 7] {σ : ℕ → K}
    {xs ys : List Check.Sum} (hx : Zeroes σ xs) (he : matchesRows xs ys = true) :
    Zeroes σ ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [Zeroes]
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [matchesRows,Bool.and_eq_true] at he
      have ht := eval_modZero (σ:=σ) he.1
      rw [eval_minus,hx _ List.mem_cons_self,zero_sub,neg_eq_zero] at ht
      have hh := ih (fun t h => hx t (List.mem_cons_of_mem x h)) he.2
      intro t h
      rcases List.mem_cons.mp h with rfl|h
      · exact ht
      exact hh _ h

end J2.ThreeNinetyOne.Eleven.QuadCheck
