module

public import J2.MixedOrbit.Coordinates

/-! # Encode the third primitive, the two cubic rows and evaluation at a simple root -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour

open J2.Dense OuterFour.Encoded
namespace Data

variable {K : Type*} [Field K] {E : Term.Env K} {s : Family K}

variable {f u v h t : K[X]} {F U V H T : Sequence}

def triple (U : Sequence) := ((U.prod U).prod U).shift

def primitive (F U V H T : Sequence) :=
  let A := (F.prod T.deriv).diff ((F.deriv.prod T).scalar 4)
  A.plus (F.prod (((triple U).diff ((U.prod V).scalar 2)).plus H))

def rowBody (U V H : Sequence) :=
  ((triple U).plus ((U.prod V).scalar 6)).plus (H.scalar 3)

def body (u v h : K[X]) := X*(u*u*u)+6*(u*v)+3*h

def innerRow (S : Sequence) : Sequence := fun i =>
  match i with
  | 0 => 0
  | j+1 => even S j

theorem primitive_eq (hf : View E F f) (hu : View E U u) (hv : View E V v)
    (hh : View E H h) (ht : View E T t) (g : Three f u v h t) (i : ℕ) :
    Term.eval E (primitive F U V H T i) = 0 := by
  have he := ((hf.prod ht.deriv).diff ((hf.deriv.prod ht).scalar 4)).plus
    (hf.prod ((((hu.prod hu).prod hu).shift.diff ((hu.prod hv).scalar 2)).plus hh))
  repeat' rw [Term.eval_ofNat] at he
  norm_num at he
  have heq : f*derivative t-4*(derivative f*t)+f*(X*(u*u*u)-2*(u*v)+h) = 0 := by
    unfold Three forcing at g
    linear_combination g
  rw [map_ofNat,map_ofNat,heq] at he
  exact (he i).trans (coeff_zero _)

theorem body_view (hu : View E U u) (hv : View E V v) (hh : View E H h) :
    View E (rowBody U V H) (body u v h) := by
  have he := (((hu.prod hu).prod hu).shift.plus ((hu.prod hv).scalar 6)).plus (hh.scalar 3)
  repeat' rw [Term.eval_ofNat] at he
  norm_num at he
  rw [map_ofNat,map_ofNat] at he
  exact he

theorem body_degree (hu : u.natDegree ≤ 7) (hv : v.natDegree ≤ 15) (hh : h.natDegree ≤ 20) :
    (body u v h).natDegree ≤ 22 := by
  unfold body
  compute_degree
  all_goals omega

theorem body_eq (f u v h : K[X]) : OuterFour.row f u v h 3 = expand K 2 (body u v h)*X := by
  simp only [body,OuterFour.row,map_mul,map_add,map_ofNat,expand_X]
  ring

theorem outer_body (hb : View E H (body u v h)) (f : K[X]) (hd : (body u v h).natDegree ≤ 22)
    (i : ℕ) : Term.eval E (H.diag 22 1 i) = (atRoot 1 (OuterFour.row f u v h 3)).coeff i := by
  rw [hb.diag hd,← expand_eq_comp_X_pow,pow_one,atRoot,body_eq]

theorem inner_body (hb : View E H (body u v h)) (f : K[X]) (i : ℕ) :
    Term.eval E (innerRow H i) = (atRoot 0 (OuterFour.row f u v h 3)).coeff i := by
  rw [atRoot,body_eq,map_zero,add_zero,comp_X,mul_comm]
  cases i with
  | zero => rw [innerRow,Term.eval_ofNat,Nat.cast_zero,coeff_X_mul_zero]
  | succ i => rw [innerRow,even_eq hb,coeff_X_mul]

def atSimple (H : Sequence) (z : Term) (n : ℕ) :=
  Term.total (fun i => H i*z.power i) n

theorem simple_eq (hh : View E H h) {z : Term} {n : ℕ} (hd : h.natDegree < n) :
    Term.eval E (atSimple H z n) = h.eval (Term.eval E z) := by
  unfold View at hh
  simp only [atSimple,Term.eval_total,Term.eval_mul,Term.eval_power,hh,eval_eq_sum_range' hd]

def endRows (Z : Term) (R : Sequence) (r a b c d k w : Term) : List Term :=
  let Y := 3*Z*k.power 2*(1+w)
  let Y' := r*66*Y
  let B := 23+42*w+30*w.power 2
  Term.block 3 R ++
  [11*R 3-Z*k.power 3*B,R 4-r*27*R 3,
    2*R 5-(r*42*R 4+a*18*R 3+b*6*Y),
    3*R 6-(r*57*R 5+a*33*R 4+b*7*Y'+c*9*R 3+d*60*Y)]

theorem end_eq {p : K} {Z r a b c d k w : Term} {R : Sequence}
    (hz : Term.eval E Z = top p f 0)
    (he : ∀ i, Term.eval E (R i) = (atRoot p (OuterFour.row f u v h 3)).coeff i)
    (g : Local p f u v h (Term.eval E r) (Term.eval E a) (Term.eval E b)
      (Term.eval E c) (Term.eval E d) (Term.eval E k) (Term.eval E w)) :
    Term.Holds E (endRows Z R r a b c d k w) := by
  simp only [endRows,Term.holds_append,Term.holds_block,Term.holds_cons,Term.holds_nil,
    Term.eval_mul,Term.eval_add,Term.eval_sub,Term.eval_power,hz,he,sub_eq_zero,and_true]
  repeat' rw [Term.eval_ofNat]
  norm_num
  refine ⟨g.low,g.tail.zero,g.tail.one,?_,?_⟩
  · have h₂ := g.tail.two
    rw [g.head.second.zero] at h₂
    exact h₂
  have h₃ := g.tail.three
  rw [g.head.second.one,g.head.second.zero] at h₃
  exact h₃

def bodyTerms := rowBody solved restored high
def outerEnd :=
  endRows (zero profile 0) (bodyTerms.diag 22 1) (.lit outerRate) (.lit outerAccel)
    (linValue 8) (.lit outerThird) (linValue 9) (.input 19) (.lit outerRatio)
def innerEnd :=
  endRows (innerTop profile 0) (innerRow bodyTerms) (.lit innerRate) (.lit innerAccel)
    (linValue 20) (.lit innerThird) (linValue 21) (.input 22) (.lit innerRatio)

def cubicSystem :=
  Term.block 30 (primitive profile solved restored high (.slots 72 23)) ++
  outerEnd ++ innerEnd ++ [atSimple high (.lit mu) 21]

theorem Assigned.cubic [CharP K 61] (a : Assigned E s)
    (hx : val E.x modulus = 0) (g : Candidate E.x s) : Term.Holds E cubicSystem := by
  have hl := recover hx (a.linear g)
  have hf := profile_view E
  have hu := a.solved_view hx g
  obtain ⟨hv,hh⟩ := a.restored hx g
  have hb := body_view hu hv hh
  have hd := body_degree g.basic.du g.basic.dv g.dh
  simp only [cubicSystem,Term.holds_append,Term.holds_block,Term.holds_cons,Term.holds_nil,and_true]
  refine ⟨⟨⟨fun i _ => primitive_eq hf hu hv hh a.t g.third i,
    end_eq (top_eq hf (degree _).le 0) (outer_body hb _ hd) ?_⟩,
    end_eq (inner_top hf 0) (inner_body hb _) ?_⟩,?_⟩
  · rw [← hl 8 (by decide),← hl 9 (by decide),Term.eval_input _ (by decide),a.b,a.d,a.k]
    exact g.outer
  · rw [← hl 20 (by decide),← hl 21 (by decide),Term.eval_input _ (by decide),a.bi,a.di,a.ki]
    exact g.inner
  rw [simple_eq hh (g.dh.trans_lt (by decide))]
  exact g.simple

end Data

end J2.MixedOrbit
