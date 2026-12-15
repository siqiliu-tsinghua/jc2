module

public import J2.TwoTwentyEight.FirstSolve

/-! # The two endpoint jets, the light roots and the high coefficient rows -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight.Candidate
open Polynomial Check

def known (moving : Bool) (i : ℕ) := (lookup (label i) (solution moving)).2
def solvedD (moving : Bool) := Series.ofBook (solution moving) (dBase moving) (firstLimit moving)
def squareD (moving : Bool) := Series.prod (solvedD moving) (solvedD moving)
def scaledE (moving : Bool) := Series.diff (.scalar 9 (squareD moving)) (operator 4 19 5 (.slots 24 12))

def endRows (moving : Bool) : List Check.Sum :=
  [minus (Series.sample (scaledE moving) 14 0) (scaleSum 16 (atom 2)),
   minus (Series.sample (scaledE moving) 14 1) (scaleSum 16 (atom 3)),
   minus (Series.sample (scaledE moving).deriv 13 0)
     (scaleSum 16 (add (scaleSum (9*4798+10) (atom 2))
       (scaleSum (12*1220) (mul (known moving 4) (atom 0))))),
   minus (Series.sample (scaledE moving).deriv 13 1)
     (scaleSum 16 (add (scaleSum (9*2844-10) (atom 3))
       (scaleSum (12*1775) (mul (known moving 5) (atom 1)))))]

def rootRow (moving : Bool) (j : ℕ) :=
  let z := (j:ℤ)
  let D := Series.sample (solvedD moving) (firstLimit moving) j
  add (scaleSum (z*(z-1)*(2*z+554)) (Series.sample (.slots 24 12) 12 j)) (mul D D)

def upper (moving : Bool) (a b : ℕ) := Series.diff (.scalar a (scaledE moving)) (.scalar b (squareD moving))

def secondRows (moving : Bool) (a b k : ℕ) : List Check.Sum :=
  (endRows moving ++ [rootRow moving 2253,rootRow moving 2382]) ++
    (List.range (15-(k+1))).map fun j => upper moving a b (k+1+j)

variable {K : Type*} [Field K] [CharP K 5189] {moving : Bool} (c : Candidate K moving)

theorem known_ok {i : ℕ} (hi : i < 512) :
    Check.eval c.assign (known moving i) = c.coordinate i :=
  (c.first_solved.unit_lookup (first_unit moving) _).trans (c.val hi)

theorem solvedD_ok : ModelsCoeffs c.assign (solvedD moving) c.D :=
  c.dSeries.book c.first_solved (first_unit moving)

theorem squareD_ok : ModelsCoeffs c.assign (squareD moving) (c.D^2) := by
  rw [sq]
  exact c.solvedD_ok.prod c.solvedD_ok

theorem scaledE_ok : ModelsCoeffs c.assign (scaledE moving) (C (16:K)*c.E) := by
  have he := (c.squareD_ok.scalar 9).diff (operator_ok 4 19 5 c.vSeries)
  rw [← secondOp,c.data.second] at he
  norm_num [map_ofNat] at he ⊢
  exact he

theorem endRows_ok : Zeroes c.assign (endRows moving) := by
  have hd : (C (16:K)*c.E).natDegree ≤ 14 :=
    (natDegree_C_mul_le ..).trans (c.data.ed.trans (by cases moving <;> decide))
  have hg : (derivative (C (16:K)*c.E)).natDegree ≤ 13 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hd 1)
  have h := c.data.left.next
  have g := c.data.right.next
  rw [model_left,c.speeds.1] at h
  rw [model_right,c.speeds.2] at g
  simp only [Zeroes,endRows,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,eval_minus,Check.eval_add,Check.eval_mul,eval_scaleSum,
    c.slot (i := 0) (by decide),c.slot (i := 1) (by decide),c.slot (i := 2) (by decide),
    c.slot (i := 3) (by decide),c.known_ok (i := 4) (by decide),c.known_ok (i := 5) (by decide),
    c.scaledE_ok.sample _ hd,c.scaledE_ok.deriv.sample _ hg,derivative_C_mul,
    Polynomial.eval_mul,eval_C]
  norm_num [coordinate]
  constructor
  · linear_combination 16*h
  linear_combination 16*g

theorem rootRow_ok {j : ℕ} (hj : (model K).eval (j:K) = 0) :
    Check.eval c.assign (rootRow moving j) = 0 := by
  have h := eval_eq_zero_of_dvd_of_eval_eq_zero c.data.remainder hj
  rw [model_deriv,span] at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,eval_sub,eval_pow,eval_X,
    eval_one,eval_ofNat] at h
  rw [rootRow,Check.eval_add,eval_scaleSum,c.vSeries.sample _ c.data.vd,
    Check.eval_mul,c.solvedD_ok.sample _ c.data.dd]
  push_cast
  linear_combination h

theorem low_ok : Zeroes c.assign (endRows moving ++ [rootRow moving 2253,rootRow moving 2382]) := by
  have hp : (5189:K) = 0 := CharP.cast_eq_zero _ 5189
  apply c.endRows_ok.append
  simp only [Zeroes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  constructor
  · apply c.rootRow_ok
    norm_num [model]
    linear_combination 1219*hp
  apply c.rootRow_ok
  norm_num [model]
  linear_combination 1348*hp

theorem second_ok (a b k : ℕ)
    (h : ((a:Polynomial K)*(16*c.E)-b*c.D^2).natDegree ≤ k) :
    Zeroes c.assign (secondRows moving a b k) := by
  have he := (c.scaledE_ok.scalar a).diff (c.squareD_ok.scalar b)
  simp only [Int.cast_natCast,map_natCast,map_ofNat] at he
  apply c.low_ok.append
  apply he.rows (a := k+1) (b := 14)
  intro i hi _
  exact coeff_eq_zero_of_natDegree_lt (h.trans_lt hi)

end J2.TwoTwentyEight.Candidate
