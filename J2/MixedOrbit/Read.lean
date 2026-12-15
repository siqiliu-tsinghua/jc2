module

public import J2.MixedOrbit.Cover
public import J2.MixedOrbit.System
public import J2.OuterFour.Encoded

/-! # The inner angle reads alternating coefficients in the square variable -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour

open J2.Dense OuterFour.Encoded

variable {K : Type*} [Field K] {E : Term.Env K}
    {f u v h : K[X]} {F U V H : Sequence}

def even (s : Sequence) (i : ℕ) : Term := if 2 ∣ i then s (i/2) else 0

theorem even_eq (hf : View E F f) (i : ℕ) :
    Term.eval E (even F i) = (expand K 2 f).coeff i := by
  rw [even,coeff_expand (by decide)]
  split
  · exact hf _
  rw [Term.eval_ofNat,Nat.cast_zero]

def innerTop (F : Sequence) (j : ℕ) := even ((F.prod F).prod F) (12+j)
def innerLin (F U : Sequence) (j : ℕ) := 3*even ((F.prod F).prod U) (8+j)
def innerQuad (F U V : Sequence) (j : ℕ) :=
  3*even (F.prod ((U.prod U).shift.plus V)) (6+j)

theorem inner_top (hf : View E F f) (j : ℕ) :
    Term.eval E (innerTop F j) = top 0 f j := by
  rw [innerTop,even_eq ((hf.prod hf).prod hf),map_mul,map_mul,top,OuterFour.read,
    atRoot,OuterFour.row,map_zero,add_zero,comp_X]
  simp only [pow_succ,pow_zero,one_mul]
  rfl

theorem inner_lin (hf : View E F f) (hu : View E U u) (j : ℕ) :
    Term.eval E (innerLin F U j) = lin 0 f u j := by
  have he : OuterFour.row f u 0 0 1 = 3*(X*expand K 2 (f*f*u)) := by
    rw [OuterFour.row,map_mul,map_mul]; ring
  rw [innerLin,Term.eval_mul,show Term.eval E 3 = 3 by rw [Term.eval_ofNat]; norm_num,
    even_eq ((hf.prod hf).prod hu),lin,OuterFour.read,atRoot,he,map_zero,add_zero,comp_X,
    coeff_ofNat_mul,show Variation.baseDegree 1+j = (8+j)+1 by unfold Variation.baseDegree; omega,
    coeff_X_mul]

theorem inner_quad (hf : View E F f) (hu : View E U u) (hv : View E V v) (j : ℕ) :
    Term.eval E (innerQuad F U V j) = quad 0 f u v j := by
  have he : OuterFour.row f u v 0 2 = 3*expand K 2 (f*(X*(u*u)+v)) := by
    rw [OuterFour.row,map_mul,map_add,map_mul,map_mul,expand_X]; ring
  rw [innerQuad,Term.eval_mul,show Term.eval E 3 = 3 by rw [Term.eval_ofNat]; norm_num,
    even_eq (hf.prod ((hu.prod hu).shift.plus hv)),quad,OuterFour.read,atRoot,he,map_zero,
    add_zero,comp_X,coeff_ofNat_mul]
  rfl

namespace Data

def seed : Sequence := (Sequence.mon 1).diff ((Sequence.mon 0).scalar (.lit mu))
def profile := ((Sequence.away 4).prod (.mon 2)).prod seed
def common := ((Sequence.mon 1).prod (.away 2)).prod seed

theorem seed_view (E : Term.Env K) : View E seed (X-C (val E.x mu)) := by
  simpa only [seed,pow_one,pow_zero,mul_one,Term.eval_lit] using
    (View.mon E 1).diff ((View.mon E 0).scalar (.lit mu))

theorem profile_view (E : Term.Env K) : View E profile (lead (val E.x mu)) :=
  ((View.away E 4).prod (View.mon E 2)).prod (seed_view E)

theorem common_view (E : Term.Env K) : View E common (divisor (val E.x mu)) := by
  simpa only [common,divisor,pow_one] using ((View.mon E 1).prod (View.away E 2)).prod (seed_view E)

end Data

end J2.MixedOrbit
