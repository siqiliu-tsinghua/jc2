module

public import J2.MixedRows.Clear

/-! # Recognizing the translated square from the verified substitution table -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Fold Check

variable {K : Type*} [Field K] {T : Board K} {x r k m : ℕ} {db : Book} {q : Check.Sum}

def expected (x r k m : ℕ) : Check.Sum :=
  if r = 8 then
    Check.add (if 4 ≤ k ∧ m = 4 then [(x,76*start 4 (k-4))] else [])
      (if 8 ≤ k ∧ m = 8 then [(x*x,35*if k-8 = 0 then 1 else 0)] else [])
  else
    Check.add (if 4 ≤ k ∧ m = 4 then [(x,11*start 8 (k-4))] else [])
      (if 8 ≤ k ∧ m = 8 then [(x*x,4*start 4 (k-8))] else [])

def cellMatch (db : Book) (r k m : ℕ) (q : Check.Sum) :=
  let t := slot r k m
  let y := lookup t.1 db
  y.1 == 1 && modZero 103 (Check.add (times (1,t.2) y.2) (times (1,-1) q))

def shapeMatch (x : ℕ) (db : Book) :=
  [8,9].all fun r => (List.range 17).all fun k => (List.range 8).all fun j =>
    cellMatch db r k (j+1) (expected x r k (j+1))

variable [CharP K 103]

theorem Reduced.read_match (h : Reduced T) (g : Holds (values T) db)
    (hm : m ≤ 11) (he : cellMatch db r k m q = true) :
    T r k m = Check.eval (values T) q := by
  simp only [cellMatch,Bool.and_eq_true,beq_iff_eq] at he
  have hz := eval_modZero (σ := values T) he.2
  rw [eval_add,eval_times,value_one,mul_one,eval_times,value_one,g.lookup,he.1,Nat.cast_one,
    one_mul,h.read_slot _ _ hm] at hz
  linear_combination hz

theorem Reduced.recognize (h : Reduced T) (g : Holds (values T) db)
    (he : shapeMatch x db = true) : Shape T (value (values T) x) := by
  have hh (r : ℕ) (hr : r ∈ [8,9]) (k m : ℕ) (hm : 0 < m) (hl : m ≤ 8) :
      T r k m = Check.eval (values T) (expected x r k m) := by
    by_cases hk : k < 17
    · cases m with
      | zero => omega
      | succ j =>
        exact h.read_match g (by omega) (List.all_eq_true.mp
          (List.all_eq_true.mp (List.all_eq_true.mp he _ hr) _ (List.mem_range.mpr hk))
          _ (List.mem_range.mpr (by omega)))
    have hz : T r k m = 0 := not_ne_iff.mp fun hn =>
      hk (Nat.lt_succ_of_le (bounds (fun _ => by omega) (h.sparse r k m (fun _ => by omega) hn)).2.1)
    have h₁ : start 4 (k-4) = 0 := by
      rw [start,List.getElem?_eq_none (by change 5 ≤ k-4; omega)]; rfl
    have h₂ : start 4 (k-8) = 0 := by
      rw [start,List.getElem?_eq_none (by change 5 ≤ k-8; omega)]; rfl
    have h₃ : start 8 (k-4) = 0 := by
      rw [start,List.getElem?_eq_none (by change 7 ≤ k-4; omega)]; rfl
    rw [hz,expected]
    split_ifs <;> first | omega | simp [eval_add,Check.eval,h₁,h₂,h₃]
  constructor
  · intro k m hm hl
    rw [hh 8 (by simp) k m hm hl,expected,ite_eq_left rfl,eval_add]
    split_ifs <;> simp [Check.eval,value_mul] <;> ring_nf
    simp
  intro k m hm hl
  rw [hh 9 (by simp) k m hm hl,expected,ite_eq_right (by decide),eval_add]
  split_ifs <;> simp [Check.eval,value_mul] <;> ring

theorem Complete.forced (h : Complete T) (g : Holds (values T) db)
    (he : shapeMatch x db = true) (hc : cleared db [x] = true) : False := by
  have ht := h.extra _ (h.recognize g he)
  exact h.impossible g (by simpa using ht) hc

end J2.MixedRows
