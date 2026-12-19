module

public import J2.ThreeEightyFour.QuinticScale
public import J2.Check.SparseForm

/-! # Sparse expressions for the two leading polynomials -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K]
variable {Z : K[X]}

namespace Slots
open Check SparseForm
def u : SparseForm := .var 1 (by decide)
def a : SparseForm := .var 2 (by decide)
def b : SparseForm := .var 3 (by decide)
def c : SparseForm := .var 6 (by decide)
def d : SparseForm := .var 8 (by decide)
def e : SparseForm := .var 9 (by decide)
def h : SparseForm := .var 11 (by decide)
def k : SparseForm := .var 12 (by decide)

def form : ℕ → SparseForm
  | 0 => 1
  | 1 => u
  | 2 => a
  | 3 => b
  | 6 => c
  | 7 => -u*c
  | 8 => d
  | 9 => e
  | 10 => -a^2*c+2*a*c*u^2-2*a*d-d*u^2-2*e*u
  | 11 => h
  | 12 => k
  | _ => 0

def base : Series := fun i => (form i).code
def double : Series := base.prod base
def fourth : Series := double.prod double
def fifth : Series := base.prod fourth
def trim : Series := fun i => if i < 13 then fifth i else []
def gap : Series := (fourth.scalar 5).diff (fifth.scalar 4)
def high : Series := ((base.prod trim).scalar 6).diff (base.prod fifth)

def points (Z : K[X]) (i : ℕ) := Z.coeff (decode i)

theorem small (s : Window f G Z) : ModelsCoeffs (points Z) base Z := by
  intro i
  change eval (fun x => Z.coeff (decode x)) (form i).code = _
  rw [eval_code]
  by_cases hi : i < 13
  · interval_cases i <;> simp [form,u,a,b,c,d,e,h,k,run_mul,run_sub,run_pow,
      run_neg,run,s.unit,s.four,s.five,s.seventh,s.tenth]
  · rw [coeff_eq_zero_of_natDegree_lt (s.bound.trans_le (by omega))]
    obtain ⟨j,rfl⟩ : ∃ j, i = j+13 := ⟨i-13,by omega⟩
    change run Z.coeff (.int 0) = 0
    simp [run]

theorem fourth_root (s : Window f G Z) : ModelsCoeffs (points Z) fourth (Z^4) := by
  have hd := (small s).prod (small s)
  rw [show Z^4 = Z*Z*(Z*Z) by ring]
  exact hd.prod hd

theorem fifth_root (s : Window f G Z) : ModelsCoeffs (points Z) fifth (Z^5) := by
  rw [pow_succ']
  exact (small s).prod (fourth_root s)

theorem first (s : Window f G Z) : ModelsCoeffs (points Z) trim f := by
  intro i
  rw [trim]
  split
  next hi => rw [fifth_root s,s.head.coeff hi]
  next hi => rw [coeff_eq_zero_of_natDegree_lt (by rw [s.left]; omega)]; rfl

theorem gap_eq (s : Window f G Z) : eval (points Z) (gap 13) = 0 := by
  have hm := ((fourth_root s).scalar 5).diff ((fifth_root s).scalar 4)
  simpa only [gap,Int.cast_ofNat,s.thirteen] using hm 13

theorem high_eq (s : Window f G Z) (hi : i < 26) :
    eval (points Z) (high i) = 5*G.coeff i := by
  have hm := (((small s).prod (first s)).scalar 6).diff ((small s).prod (fifth_root s))
  simpa only [high,Int.cast_ofNat,← pow_succ',s.tail.coeff hi,coeff_C_mul] using hm i

end Slots

end J2.ThreeEightyFour.Quintic
