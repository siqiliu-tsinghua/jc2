module

public import J2.OuterFour.Encoded

/-! # The first primitive and the first varying diagonal as a linear system -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial

open J2.Dense

namespace Encoded

variable {K : Type*} [Field K] {E : Term.Env K} {f u v N M : K[X]}
    {F U V A B : Sequence} {r a b c d k t w : K}

variable {R P L Q D S T W : Term}

def primitive (F U A : Sequence) : Sequence :=
  ((F.prod A.deriv).diff (((F.deriv).prod A).scalar 3)).diff (F.prod U)

def linear (F U A : Sequence) (R P L Q D S : Term) : List Term :=
  let Z := zero F
  let Y := one F U
  Term.block 15 (primitive F U A) ++
  [firstRow F U 8,Y 0-3*Z 0*S,Y 1-R*105*Y 0,
   2*Y 2-(R*120*Y 1+P*90*Y 0+L*12*Z 0),
   3*Y 3-(R*135*Y 2+P*105*Y 1+L*13*Z 1+Q*75*Y 0+D*126*Z 0)]

theorem primitive_eq (hf : View E F f) (hu : View E U u) (hn : View E A N)
    (h : One f u N) (i : ℕ) : Term.eval E (primitive F U A i) = 0 := by
  have hv := ((hf.prod hn.deriv).diff ((hf.deriv.prod hn).scalar 3)).diff (hf.prod hu)
  rw [Term.eval_ofNat] at hv
  norm_num at hv
  rw [map_ofNat,← mul_assoc,h,sub_self] at hv
  exact (hv i).trans (coeff_zero _)

theorem linear_eq (hf : View E F f) (hu : View E U u) (hn : View E A N)
    (df : f.natDegree ≤ 7) (du : u.natDegree ≤ 7)
    (h : One f u N) (hl : low 1 f u = 0)
    (hs : First (top 1 f) (lin 1 f u) (Term.eval E R) (Term.eval E P) (Term.eval E L)
      (Term.eval E Q) (Term.eval E D) (Term.eval E S)) :
    Term.Holds E (linear F U A R P L Q D S) := by
  rw [linear,Term.holds_append,Term.holds_block]
  refine ⟨fun i _ => primitive_eq hf hu hn h i,?_⟩
  simp only [Term.holds_cons,Term.holds_nil,Term.eval_sub,Term.eval_add,Term.eval_mul,
    lin_eq hf hu df du,top_eq hf df,first_eq hf hu df du,sub_eq_zero,and_true]
  repeat' rw [Term.eval_ofNat]
  norm_num
  exact ⟨hl,hs.zero,hs.one,hs.two,hs.three⟩

end Encoded

end J2.OuterFour
