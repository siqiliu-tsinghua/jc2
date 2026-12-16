module

public import J2.FiveRows.Degenerate
public import J2.Check.Labels

/-! # Verification interface for the nine rows and the two conditional equations -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Fold Check

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}

def number (r k m : ℕ) := r*160+k*10+m
def coord (T : Board K) (i : ℕ) := T (i/160) (i%160/10) (i%10)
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
  let m := i/10
  let r := i%10
  if r = 6 ∧ m ≤ 9 then
    line 6 7 (jacWeight 8 12) k m ++ if k = 17 ∧ m = 6 then atom 0 0 6 (-1) else []
  else if r = 7 ∧ m ≤ 6 then
    line 6 8 (jacWeight 8 18) k m ++ if 11 ≤ k then atom 7 (k-11) m (-2) else []
  else if r = 8 ∧ m ≤ 6 then
    line 7 8 (jacWeight 12 18) k m ++ if 11 ≤ k then squares 6 (k-11) m (-3) else []
  else if r = 5 ∧ m ≤ 2 then
    squares 5 k m 1 ++ atom 6 k m (-1)
  else if 0 < r ∧ r ≤ 4 ∧ k ≤ r+1 ∧ m ≤ 6 ∧ 6*k < Sixteen.precision r+m then
    line r 6 (logWeight 8 r) k m
  else []

def extra (a _ : ℕ) : Row :=
  if a = 92 ∨ a = 139 then (List.range 8).flatMap fun k => atom 6 k 5 (a^k) else []

theorem row_cat {σ : ℕ → K} {a b : Row} :
    rowValue σ (a++b) = rowValue σ a + rowValue σ b := by simp [rowValue]

namespace Reduced
variable (h : Reduced T)
include h

theorem read_slot (r k : ℕ) (hm : m ≤ limit r) :
    (((slot r k m).2):K)*value (values T) (slot r k m).1 = T r k m := by
  unfold slot
  split
  · subst m; simp [value_one,h.corner]
  split
  · rename_i he
    obtain ⟨hr,hk,hm⟩ := cell_bounds hm he
    simp only [Int.cast_one,one_mul]
    refine (value_wide (coord T) (by unfold number; omega : number r k m < 1536)).trans ?_
    unfold coord number
    congr 1 <;> omega
  · rename_i he
    simp only [Int.cast_zero,zero_mul]
    exact (not_ne_iff.mp fun hn => he (h.sparse r k m hm hn)).symm

theorem eval_atom (r k : ℕ) (hm : m ≤ limit r) (c : ℤ) :
    rowValue (values T) (atom r k m c) = (c:K)*T r k m := by
  rw [atom,row_pair,h.read_slot r k hm,value_one,Int.cast_one,one_mul,mul_one]

theorem eval_line (r s : ℕ) (w : Fold.Kernel ℤ) (k : ℕ) (hr : m ≤ limit r) (hs : m ≤ limit s) :
    rowValue (values T) (line r s w k m) = Fold.row (T r) (T s) (Fold.coeffs w) k m := by
  simp only [line,row_range,row_pair,Fold.row,Fold.coeffs]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b hb
  rw [h.read_slot r a ((Nat.le_of_lt_succ (Finset.mem_range.mp hb)).trans hr),
    h.read_slot s _ ((Nat.sub_le m b).trans hs)]

theorem eval_squares (r k : ℕ) (hm : m ≤ limit r) (c : ℤ) :
    rowValue (values T) (squares r k m c) = (c:K)*FiveTable.square (T r) k m := by
  rw [squares,h.eval_line _ _ _ _ hm hm]
  simp only [FiveTable.square,Fold.row,Fold.coeffs,Int.cast_one,one_mul,Finset.mul_sum,mul_assoc]

theorem solution : Solution (values T) system := by
  intro k i
  have h6 : limit 6 = 9 := rfl
  have h7 : limit 7 = 9 := rfl
  simp only [system]
  split
  · rename_i hh
    rw [row_cat,h.eval_line _ _ _ _ hh.2 hh.2,h.fg _ _ hh.2]
    split
    · rw [h.eval_atom _ _ (by decide)]; ring
    rw [zero_add]; rfl
  split
  · rename_i hh
    rw [row_cat,h.eval_line _ _ _ _ (by omega) hh.2,h.fd _ _ hh.2]
    split
    · rw [h.eval_atom _ _ (by omega)]; push_cast; ring
    rw [zero_add]; rfl
  split
  · rename_i hh
    rw [row_cat,h.eval_line _ _ _ _ (by omega) hh.2,h.gd _ _ hh.2]
    split
    · rw [h.eval_squares _ _ (by omega)]; push_cast; ring
    rw [zero_add]; rfl
  split
  · rename_i hh
    rw [row_cat,h.eval_squares _ _ hh.2,h.eval_atom _ _ (by omega),h.sq _ _ hh.2]
    push_cast; ring
  split
  · rename_i hh
    obtain ⟨ha,hb,hk,hm,ht⟩ := hh
    have hh : limit (i%10) = 6 := by unfold limit; split_ifs <;> omega
    rw [h.eval_line _ _ _ _ (by omega) (by omega),h.moments _ ha hb _ _ hk hm ht]
  rfl

end Reduced

theorem Complete.extra_solution (h : Complete T) (hf : Flat T) :
    Solution (values T) FiveRows.extra := by
  intro a _
  rw [FiveRows.extra]
  split
  · rename_i ha
    have ht : vanishes T a := by
      rcases ha with rfl|rfl
      · exact (h.extra hf).1
      exact (h.extra hf).2
    rw [row_range]
    simpa only [vanishes,h.eval_atom 6 _ (by decide : 5 ≤ limit 6),Int.cast_pow,Int.cast_natCast,
      mul_comm] using ht
  rfl

end J2.FiveRows
