module

public import J2.OuterFour.Contacts
public import J2.Dense.View

/-! # Coefficient expressions for the first three rows at one -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial

open J2.Dense

namespace Encoded

variable {K : Type*} [Field K] {E : Term.Env K} {f u v N M : K[X]}
    {F U V A B : Sequence} {r a b c d k t w : K}

def zero (F : Sequence) (i : ℕ) :=
  ((F.prod F).prod F).diag 21 0 (12+i)

def firstRow (F U : Sequence) (i : ℕ) :=
  3*((F.prod F).prod U).diag 21 1 i

def one (F U : Sequence) (i : ℕ) := firstRow F U (9+i)

def two (F U V : Sequence) (i : ℕ) :=
  3*(F.prod (((U.prod U).shift).plus V)).diag 22 0 (6+i)

theorem top_eq (h : View E F f) (hf : f.natDegree ≤ 7) (i : ℕ) :
    Term.eval E (zero F i) = top 1 f i := by
  have hd : (f*f*f).natDegree ≤ 21 :=
    natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add hf hf)) hf)
  rw [zero,((h.prod h).prod h).diag hd,← expand_eq_comp_X_pow,top,read,atRoot,row]
  simp only [map_mul,pow_zero,mul_one,Variation.baseDegree,pow_succ,one_mul,Nat.mul_zero,Nat.sub_zero]

theorem first_eq (h : View E F f) (g : View E U u) (hf : f.natDegree ≤ 7)
    (hu : u.natDegree ≤ 7) (i : ℕ) :
    Term.eval E (firstRow F U i) = (atRoot 1 (row f u 0 0 1)).coeff i := by
  have hd : (f*f*u).natDegree ≤ 21 :=
    natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add hf hf)) hu)
  have he : row f u 0 0 1 = 3*(expand K 2 (f*f*u)*X^1) := by
    rw [row,map_mul,map_mul]
    ring
  rw [firstRow,Term.eval_mul,show Term.eval E 3 = 3 by rw [Term.eval_ofNat]; norm_num,((h.prod h).prod g).diag hd,
    ← expand_eq_comp_X_pow,he,atRoot,mul_comp (3:K[X]),
    show (3:K[X]).comp (X+C 1) = 3 by rw [ofNat_comp]; norm_num,coeff_ofNat_mul]

theorem lin_eq (h : View E F f) (g : View E U u) (hf : f.natDegree ≤ 7)
    (hu : u.natDegree ≤ 7) (i : ℕ) :
    Term.eval E (one F U i) = lin 1 f u i :=
  first_eq h g hf hu (9+i)

theorem quad_eq (h : View E F f) (g : View E U u) (l : View E V v)
    (hf : f.natDegree ≤ 7) (hu : u.natDegree ≤ 7) (hv : v.natDegree ≤ 15) (i : ℕ) :
    Term.eval E (two F U V i) = quad 1 f u v i := by
  have hd : (f*(X*(u*u)+v)).natDegree ≤ 22 := by
    apply natDegree_mul_le.trans
    refine Nat.add_le_add hf (natDegree_add_le_of_degree_le ?_ hv)
    exact natDegree_mul_le.trans
      (Nat.add_le_add natDegree_X.le (natDegree_mul_le.trans (Nat.add_le_add hu hu)))
  have he : row f u v 0 2 = 3*expand K 2 (f*(X*(u*u)+v)) := by
    rw [row,map_mul,map_add,map_mul,map_mul,expand_X]
    ring
  rw [two,Term.eval_mul,show Term.eval E 3 = 3 by rw [Term.eval_ofNat]; norm_num,
    (h.prod ((g.prod g).shift.plus l)).diag hd,← expand_eq_comp_X_pow,pow_zero,mul_one,
    quad,read,atRoot,he,mul_comp (3:K[X]),
    show (3:K[X]).comp (X+C 1) = 3 by rw [ofNat_comp]; norm_num,coeff_ofNat_mul]
  rfl

end Encoded

end J2.OuterFour
