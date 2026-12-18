module

public import J2.Fourteen360.Initial
public import J2.Check.Labels
public import J2.Check.Modular

/-! # Reading the sparse variables and three auxiliary series -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Fold Check

variable {K : Type*} [Field K] {F G : Series K} {P Q : Plane K}
    {L b e J : K} {k m i j : ℕ}

def cell (r k m : ℕ) : Bool :=
  if r = 2 then decide (0 < m) && admissible 0 k (m-1)
  else if r = 3 then decide ((k = 0 ∧ m = 1) ∨ k = 1 ∨ k = 2 ∨ (k = 3 ∧ m ≤ 4))
  else admissible r k m

def initial (r k : ℕ) :=
  if r ≤ 1 then seed r k
  else if r = 3 then [0,1,545,545][k]?.getD 0 else 0

def board (F G : Series K) (L : K) : ℕ → Series K
  | 0 => F
  | 1 => G
  | 2 => fun k => delay (fun j => L*F k j)
  | 3 => fun k => match k with
    | 0 => fun m => if m = 1 then L else 0
    | 1 => conv (F 1) (F 1)
    | 2 => undo L (third F)
    | 3 => undo L (undo L (third F))
    | _ => fun _ => 0
  | _ => fun _ _ => 0

def key (r k m : ℕ) := label ((r*11+k)*9+m)

def slot (r k m : ℕ) : Term :=
  if m = 0 then (1,initial r k)
  else if cell r k m then (key r k m,1) else (1,0)

def coord (F G : Series K) (L : K) (i : ℕ) := board F G L (i/9/11) (i/9%11) (i%9)
def sample (F G : Series K) (L : K) (x : ℕ) := coord F G L (decode x)

theorem small {r : ℕ} (h : cell r k m = true) : r < 4 ∧ k < 11 := by
  unfold cell admissible at h
  split_ifs at h <;> simp only [Bool.and_eq_true,decide_eq_true_eq] at h <;> omega

namespace Reduced

variable (h : Reduced F G L)
include h

theorem head (r k : ℕ) : board F G L r k 0 = initial r k := by
  match r with
  | 0 => exact h.headF _
  | 1 => exact h.headG _
  | 2 => simp [board,initial,delay]
  | 3 =>
    match k with
    | 0 => simp [board,initial]
    | 1 | 2 | 3 =>
      norm_num [board,initial,undo,conv,third,h.headF,seed]
    | k+4 => simp [board,initial]
  | r+4 => simp [board,initial]

theorem sparse (r k : ℕ) (hm : m ≤ 8) (hn : board F G L r k m ≠ 0) : cell r k m = true := by
  match r with
  | 0 => exact h.first _ _ hm hn
  | 1 => exact h.second _ _ hm hn
  | 2 =>
    cases m with
    | zero => exact False.elim (hn rfl)
    | succ m =>
      have he := h.first k m (by omega) (right_ne_zero_of_mul hn)
      simpa [cell] using he
  | 3 =>
    match k with
    | 0 =>
      by_cases hh : m = 1
      · simp [cell,hh]
      simp [board,hh] at hn
    | 1 | 2 => simp [cell]
    | 3 =>
      have ht : m ≤ 4 := by
        by_contra! hi
        exact hn (h.cubic _ hi hm)
      simp [cell,ht]
    | _+4 => exact False.elim (hn rfl)
  | _+4 => exact False.elim (hn rfl)

theorem read_slot (r k : ℕ) (hm : m ≤ 8) :
    (((slot r k m).2):K)*value (sample F G L) (slot r k m).1 = board F G L r k m := by
  unfold slot
  split
  · subst m; simp [value_one,h.head]
  split
  · rename_i he
    have ⟨hr,hk⟩ := small he
    simp only [Int.cast_one,one_mul]
    refine (value_wide (coord F G L) (by omega : (r*11+k)*9+m < 1536)).trans ?_
    unfold coord
    congr 1 <;> omega
  · rename_i he
    simp only [Int.cast_zero,zero_mul]
    exact (not_ne_iff.mp fun hn => he (h.sparse r k hm hn)).symm

theorem read_weight : value (sample F G L) (key 3 0 1) = L := by
  simpa [slot,cell,board] using h.read_slot 3 0 (by decide : 1 ≤ 8)

end Reduced

end J2.Fourteen360
