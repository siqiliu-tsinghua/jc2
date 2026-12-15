module

public import J2.Dense.Triples
public import J2.Check.Horner

/-! # Degree and evaluation of a coefficient list with nonzero leading coefficient -/

@[expose] public section
noncomputable section
namespace J2.Dense
open Polynomial

variable {K : Type*} [Field K] {w : ℕ} {u v s : List ℤ}

theorem horner_degree (K : Type*) [Field K] (l : List ℤ) (z : ℤ) (hz : (z:K) ≠ 0) :
    Check.Horner.val (X:K[X]) (l++[z]) ≠ 0 ∧
    (Check.Horner.val (X:K[X]) (l++[z])).natDegree = l.length := by
  induction l with
  | nil =>
    simp only [List.nil_append,List.length_nil,Check.Horner.val,mul_zero,add_zero]
    rw [← map_intCast (C : K →+* K[X]),natDegree_C]
    exact ⟨C_ne_zero.mpr hz,rfl⟩
  | cons a l ih =>
    rw [List.cons_append,List.length_cons,Check.Horner.val]
    have he : ((a:K[X])+X*Check.Horner.val X (l++[z])).natDegree = l.length+1 := by
      rw [natDegree_add_eq_right_of_natDegree_lt,natDegree_X_mul ih.1,ih.2]
      rw [← map_intCast (C : K →+* K[X]),natDegree_C,natDegree_X_mul ih.1]
      omega
    exact ⟨ne_zero_of_natDegree_gt ((Nat.succ_pos l.length).trans_eq he.symm),he⟩

theorem horner_eval (x : K) (l : List ℤ) :
    (Check.Horner.val (X:K[X]) l).eval x = Check.Horner.val x l := by
  simpa using Check.Horner.map_val (evalRingHom x) X l

end J2.Dense
