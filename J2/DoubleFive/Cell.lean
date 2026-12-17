module

public import J2.DoubleFive.Code

/-! # Sparse expansion of the basis elements as signed monomials -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open Check MvPolynomial

namespace Code

variable {K : Type*} [Field K] {a b d : K} {σ : ℕ → K} {e : ℕ}

structure Cell where
  i : ℕ
  t : ℕ
  p : ℕ
  key : ℕ
  sign : ℤ

def Cell.run (σ : ℕ → K) (a b d : K) (x : Cell) :=
  C ((x.sign:K)*value σ x.key) * atom a b d x.i x.t x.p

def tag (e i n : ℕ) := if i = 0 then 1 else label (16+325*(e-5)+13*i+n)

def parts (i p k : ℕ) : ℕ → List Cell
  | 0 => [⟨i,0,p,k,1⟩]
  | 1 => [⟨i,1,p,k,1⟩]
  | 2 => [⟨i,1,p,k,1⟩,⟨i+3,0,p,D*k,-1⟩]
  | _ => [⟨i,1,p,k,1⟩,⟨i,0,p+1,k,1⟩,⟨i+3,0,p,D*k,-1⟩,⟨i+4,0,p,A*D*k,1⟩]

def cells (e : ℕ) (x : ℕ × ℕ) :=
  parts x.1 (level e x.1 x.2) (tag e x.1 x.2) (mode e x.1 x.2)

def table (e : ℕ) := (indices e).flatMap (cells e)

def plane (σ : ℕ → K) (a b d : K) (l : List Cell) :=
  (l.map (Cell.run σ a b d)).sum

theorem Values.parts_ok (h : Values σ a b d) (i p k m : ℕ) :
    plane σ a b d (parts i p k m) =
      C (value σ k)*(x K^i*(part a b d m*quad a b d^p)) := by
  match m with
  | 0 | 1 | 2 | _+3 =>
    simp only [plane,parts,part,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Cell.run,atom,pow_zero,pow_one,value_mul,h.ha,h.hd,Int.cast_one,Int.cast_neg,
      map_neg,map_mul,map_one,pow_add,quad]
    ring

theorem Values.cells_ok (h : Values σ a b d) (e : ℕ) (x : ℕ × ℕ) :
    plane σ a b d (cells e x) =
      C (value σ (tag e x.1 x.2))*term a b d e x.1 x.2 := by
  rw [cells,h.parts_ok,term,core]

theorem Values.table_ok (h : Values σ a b d) (v : ℕ × ℕ → K)
    (ht : ∀ i n, Slot e i n → value σ (tag e i n) = v (i,n)) :
    plane σ a b d (table e) = expansion e a b d v := by
  have hl : (indices e).Nodup := List.Nodup.filter _ (List.nodup_range.product List.nodup_range)
  have he (l : List (ℕ × ℕ)) : plane σ a b d (l.flatMap (cells e)) =
      (l.map fun x => C (value σ (tag e x.1 x.2))*term a b d e x.1 x.2).sum := by
    induction l with
    | nil => simp [plane]
    | cons x l ih =>
      rw [List.flatMap_cons,List.map_cons,List.sum_cons,← ih,← h.cells_ok]
      simp [plane]
  rw [table,he,← List.sum_toFinset _ hl,expansion]
  apply Finset.sum_congr rfl
  rintro ⟨i,n⟩ hi
  simp only [ht _ _ (mem_slots.mp hi)]

end Code

end J2.DoubleFive
