module

public import J2.MixedRows.Complete
public import J2.Check.Labels

/-! # Encoding all eleven rows of the mixed chart in the coefficient checker -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Fold Check

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}

def number (r k m : ℕ) := ((if r = 10 then 103 else 10*r)+k)*12+m
def coord (T : Board K) (i : ℕ) :=
  let j := i/12
  if j < 90 then T (j/10) (j%10) (i%12)
  else if j < 103 then T 9 (j-90) (i%12) else T 10 (j-103) (i%12)
def values (T : Board K) (x : ℕ) := coord T (decode x)

def slot (r k m : ℕ) : Term :=
  if m = 0 then (1,start r k)
  else if cell r k m then (label (number r k m),1) else (1,0)

def atom (r k m : ℕ) (c : ℤ) := pairRow (slot r k m) (1,1) c

def line (r s : ℕ) (w : Fold.Kernel ℤ) (k m : ℕ) : Row :=
  (List.range (k+1)).flatMap fun a =>
    (List.range (m+1)).flatMap fun b =>
      pairRow (slot r a b) (slot s (k-a) (m-b)) (w a b (k-a) (m-b))

def squares (r k m : ℕ) (c : ℤ) := line r r (fun _ _ _ _ => c) k m

def system (k i : ℕ) : Row :=
  let m := i/11
  let r := i%11
  if r = 8 ∧ m ≤ 11 then
    line 8 9 (jacWeight 8 12) k m ++ if k = 17 ∧ m = 6 then atom 0 0 6 (-1) else []
  else if r = 9 ∧ m ≤ 11 then
    line 8 10 (jacWeight 8 18) k m ++ if 11 ≤ k then atom 9 (k-11) m (-2) else []
  else if r = 10 ∧ m ≤ 11 then
    line 9 10 (jacWeight 12 18) k m ++ if 11 ≤ k then squares 8 (k-11) m (-3) else []
  else if 0 < r ∧ r ≤ 7 ∧ m ≤ 11 ∧ 6*k < Sixteen.precision r+m then
    line r 8 (logWeight 8 r) k m
  else []

theorem access (T : Board K) (h : cell r k m = true) (hm : m ≤ 11) :
    value (values T) (label (number r k m)) = T r k m := by
  have ⟨hr,hk,_⟩ := bounds (fun _ => hm) h
  have hs := cell_spec.mp h
  refine (value_wide (coord T) (by unfold number; split <;> omega : number r k m < 1536)).trans ?_
  simp only [coord,number]
  split_ifs <;> first | omega | congr 1 <;> omega

theorem row_cat {σ : ℕ → K} {a b : Row} :
    rowValue σ (a++b) = rowValue σ a + rowValue σ b := by simp [rowValue]

namespace Reduced
variable (h : Reduced T)
include h

theorem read_slot (r k : ℕ) (hm : m ≤ 11) :
    (((slot r k m).2):K)*value (values T) (slot r k m).1 = T r k m := by
  unfold slot
  split
  · subst m; simp [value_one,h.corner]
  split
  · rename_i he
    simp only [Int.cast_one,one_mul]
    exact access T he hm
  · rename_i he
    simp only [Int.cast_zero,zero_mul]
    exact (not_ne_iff.mp fun hn => he (h.sparse r k m (fun _ => hm) hn)).symm

theorem eval_atom (r k : ℕ) (hm : m ≤ 11) (c : ℤ) :
    rowValue (values T) (atom r k m c) = (c:K)*T r k m := by
  rw [atom,row_pair,h.read_slot r k hm,value_one,Int.cast_one,one_mul,mul_one]

theorem eval_line (r s : ℕ) (w : Fold.Kernel ℤ) (k : ℕ) (hr : m ≤ 11) (hs : m ≤ 11) :
    rowValue (values T) (line r s w k m) = Fold.row (T r) (T s) (Fold.coeffs w) k m := by
  simp only [line,row_range,row_pair,Fold.row,Fold.coeffs]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b hb
  rw [h.read_slot r a ((Nat.le_of_lt_succ (Finset.mem_range.mp hb)).trans hr),
    h.read_slot s _ ((Nat.sub_le m b).trans hs)]

theorem eval_squares (r k : ℕ) (hm : m ≤ 11) (c : ℤ) :
    rowValue (values T) (squares r k m c) = (c:K)*FiveTable.square (T r) k m := by
  rw [squares,h.eval_line _ _ _ _ hm hm]
  simp only [FiveTable.square,Fold.row,Fold.coeffs,Int.cast_one,one_mul,Finset.mul_sum,mul_assoc]

theorem solution : Solution (values T) system := by
  intro k i
  simp only [system]
  split
  · rename_i hh
    rw [row_cat,h.eval_line _ _ _ _ hh.2 hh.2,h.fg]
    split
    · rw [h.eval_atom _ _ (by decide)]; ring
    rw [zero_add]; rfl
  split
  · rename_i hh
    rw [row_cat,h.eval_line _ _ _ _ hh.2 hh.2,h.fd _ _ hh.2]
    split
    · rw [h.eval_atom _ _ hh.2]; push_cast; ring
    rw [zero_add]; rfl
  split
  · rename_i hh
    rw [row_cat,h.eval_line _ _ _ _ hh.2 hh.2,h.gd _ _ hh.2]
    split
    · rw [h.eval_squares _ _ hh.2]; push_cast; ring
    rw [zero_add]; rfl
  split
  · rename_i hh
    obtain ⟨ha,hb,hm,ht⟩ := hh
    rw [h.eval_line _ _ _ _ hm hm,h.moments _ ha hb _ _ ht]
  rfl

end Reduced

end J2.MixedRows
