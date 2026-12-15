module

public import J2.OuterFour.Linear

/-! # The second primitive, dispersion bound and second varying diagonal -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial

open J2.Dense

namespace Encoded

variable {K : Type*} [Field K] {E : Term.Env K} {f u v N M : K[X]}
    {F U V A B : Sequence} {r a b c d k t w : K}

variable {R P L Q D S T W : Term}

def secondPrimitive (F U V B : Sequence) :=
  let left := (F.prod (B.plus (B.deriv.shift.scalar 2))).diff
    ((F.deriv.shift.prod B).scalar 7)
  left.diff (F.prod ((V.scalar 4).diff ((U.prod U).shift.scalar 5)))

def upper (F U V : Sequence) (T : Term) :=
  ((V.shift.scalar 4).diff (U.prod U).shift.shift).plus
    ((F.prod (F.deriv.shift.diff F)).scalar (4*T))

def quadratic (F U V B : Sequence) (R P L Q D S T W : Term) : List Term :=
  let Z := zero F
  let Y := one F U
  let X := two F U V
  Term.block 31 (secondPrimitive F U V B) ++
  Term.block 8 (fun i => upper F U V T (9+i)) ++
  [X 0-3*Z 0*S*S*(1+W),X 1-R*66*X 0,
   2*X 2-(R*81*X 1+P*54*X 0+L*9*Y 0),
   3*X 3-(R*96*X 2+P*69*X 1+L*10*Y 1+Q*42*X 0+D*93*Y 0)]

theorem second_eq (hf : View E F f) (hu : View E U u) (hv : View E V v) (hm : View E B M)
    (h : Two f u v M) (i : ℕ) : Term.eval E (secondPrimitive F U V B i) = 0 := by
  have hw :=
    ((hf.prod (hm.plus (hm.deriv.shift.scalar 2))).diff
      ((hf.deriv.shift.prod hm).scalar 7)).diff
      (hf.prod ((hv.scalar 4).diff ((hu.prod hu).shift.scalar 5)))
  repeat' rw [Term.eval_ofNat] at hw
  norm_num at hw
  simp only [map_ofNat,← mul_assoc,← sq] at hw
  rw [h,sub_self] at hw
  exact (hw i).trans (coeff_zero _)

theorem upper_eq (hf : View E F f) (hu : View E U u) (hv : View E V v)
    (ht : Term.eval E T = t^2) (h : (Physical.dispersion t f u v).natDegree ≤ 8)
    (i : ℕ) : Term.eval E (upper F U V T (9+i)) = 0 := by
  have hw := ((hv.shift.scalar 4).diff (hu.prod hu).shift.shift).plus
    ((hf.prod (hf.deriv.shift.diff hf)).scalar (4*T))
  rw [Term.eval_mul,ht,Term.eval_ofNat] at hw
  norm_num at hw
  rw [map_ofNat] at hw
  have he : 4*(X*v)-X*(X*(u*u))+4*C t^2*(f*(X*derivative f-f)) =
      Physical.dispersion t f u v := by unfold Physical.dispersion; ring
  rw [he] at hw
  exact (hw (9+i)).trans (coeff_eq_zero_of_natDegree_lt (by omega))

theorem quadratic_eq (hf : View E F f) (hu : View E U u) (hv : View E V v) (hm : View E B M)
    (ht : Term.eval E T = t^2) (df : f.natDegree ≤ 7) (du : u.natDegree ≤ 7)
    (dv : v.natDegree ≤ 15) (h : Two f u v M)
    (hg : (Physical.dispersion t f u v).natDegree ≤ 8)
    (hs : Second (top 1 f) (lin 1 f u) (quad 1 f u v) (Term.eval E R) (Term.eval E P)
      (Term.eval E L) (Term.eval E Q) (Term.eval E D) (Term.eval E S) (Term.eval E W)) :
    Term.Holds E (quadratic F U V B R P L Q D S T W) := by
  simp only [quadratic,Term.holds_append,Term.holds_block]
  refine ⟨⟨fun i _ => second_eq hf hu hv hm h i,fun i _ => upper_eq hf hu hv ht hg i⟩,?_⟩
  simp only [Term.holds_cons,Term.holds_nil,Term.eval_sub,Term.eval_add,Term.eval_mul,
    lin_eq hf hu df du,top_eq hf df,quad_eq hf hu hv df du dv,sub_eq_zero,and_true]
  repeat' rw [Term.eval_ofNat]
  norm_num
  exact ⟨by rw [hs.zero,sq,← mul_assoc],hs.one,hs.two,hs.three⟩

end Encoded

end J2.OuterFour
