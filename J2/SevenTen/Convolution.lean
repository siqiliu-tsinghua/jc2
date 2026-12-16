module

public import J2.SevenTen.Field
public import J2.SevenTen.Formal

/-! # Checking weighted convolutions on finite intervals -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Certificate
open Check Check.Lanes Polynomial

abbrev Table := ℕ → Tagged.Groups

/-- The first l entries have been discarded. -/
def takeRow (l : ℕ) (F : Table) (i : ℕ) : Bundle :=
  if i < l then 0 else .row (F i)

/-- Skip the terms which vanish by the two lower bounds. -/
def convolution (a b c : ℤ) (l r : ℕ) (F G : Table) (n : ℕ) : Bundle :=
  Bundle.total (fun i =>
    if i < l ∨ n-i < r then 0
    else .form (.int (a+b*i+c*↑(n-i))) * Bundle.row (F i) * Bundle.row (G (n-i))) (n+1)

def product := convolution 1 0 0

def test (l N : ℕ) (F : Table) (v : ℕ → Bundle) :=
  (List.range N).all fun i => Bundle.test 73 (takeRow l F i - v i)

variable {K : Type*} [Field K] {e : Form.Env K} {p q : K[X]}
  {F G : Table} {l r M N n : ℕ}

def Reads (e : Form.Env K) (l N : ℕ) (F : Table) (p : K[X]) :=
  ∀ i < N, Bundle.eval e (takeRow l F i) = p.coeff i

theorem Reads.get (h : Reads e l M F p) (hi : l ≤ n) (hn : n < M) :
    Bundle.eval e (.row (F n)) = p.coeff n := by
  simpa only [takeRow,ite_eq_right (not_lt.mpr hi)] using h _ hn

theorem Reads.zero (h : Reads e l M F p) (hi : n < l) (hm : n < M) : p.coeff n = 0 := by
  rw [← h _ hm,takeRow,ite_eq_left hi,Bundle.eval_ofNat,Nat.cast_zero]

theorem Reads.high (h : Reads e 0 M F p) (l : ℕ) : Reads e l M F (Formal.high l p) := by
  intro i hi
  rw [Formal.coeff_high,takeRow]
  split
  · rw [Bundle.eval_ofNat,Nat.cast_zero]
  · exact h.get (Nat.zero_le _) hi

theorem Reads.mix (hp : Reads e l M F p) (hq : Reads e r N G q)
    (a b c : ℤ) (hm : l ≤ M) (hn : r ≤ N) (hi : n < M+r) (hj : n < N+l) :
    Bundle.eval e (convolution a b c l r F G n) = (Formal.mix a b c p q).coeff n := by
  rw [convolution,Bundle.eval_total,Formal.coeff_mix]
  refine Finset.sum_congr rfl fun i hit => ?_
  have hi' := Finset.mem_range.mp hit
  split
  next h =>
    rw [Bundle.eval_ofNat,Nat.cast_zero]
    rcases h with h|h
    · rw [hp.zero h (by omega),mul_zero,zero_mul]
    · rw [hq.zero h (by omega),mul_zero]
  next h =>
    rw [Bundle.eval_mul,Bundle.eval_mul,Bundle.eval_form,Form.eval_int,
      hp.get (by omega) (by omega),hq.get (by omega) (by omega)]
    push_cast
    rfl

theorem Reads.mul (hp : Reads e l M F p) (hq : Reads e r N G q)
    (hm : l ≤ M) (hn : r ≤ N) (hi : n < M+r) (hj : n < N+l) :
    Bundle.eval e (product l r F G n) = (p*q).coeff n := by
  rw [product,hp.mix hq _ _ _ hm hn hi hj]
  simp [Formal.mix]

theorem read_test [CharP K 73] {v : ℕ → Bundle}
    (ht : test l N F v = true) (h : ∀ i < N, Bundle.eval e (v i) = p.coeff i) :
    Reads e l N F p := by
  intro i hi
  have he := Bundle.verified e (by decide : 0 < 73) (by decide)
    (List.all_eq_true.mp ht i (List.mem_range.mpr hi))
  rwa [Bundle.eval_sub,sub_eq_zero,h i hi] at he

end J2.SevenTen.Certificate
