module

public import J2.Fourteen392.Rotations
public import J2.Dense.Triples

/-! # 用相对尺度的九次幂分离位置和首角 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Orbit360 Check.Horner Check.Packed Check.Lanes.Quotient

variable {K : Type*} [Field K] [CharP K 29] {a b z w j t η x : K}

/-- 升幂排列的位置多项式系数。 -/
structure Shape (R : Type*) where
  c : R
  b : R
  a : R
  e : R

def Shape.total {R : Type*} [Add R] (p : Shape R) := p.c + p.b + p.a + p.e

def locus (big : Bool) := if big then threeP else oneP

def site (big : Bool) (b : K) : Shape K :=
  if big then ⟨val b threeC,b,val b threeA,1⟩ else ⟨b,1,0,0⟩

def Shape.poly (p : Shape K) : K[X] :=
  C p.c + C p.b*X + C p.a*X^2 + C p.e*X^3

def key (big : Bool) (i : ℕ) (b z : K) :=
  (site big b).total^7 * val (val z (turn i)) constantJ * (b+z)^9 /
    ((site big b).c^7 * val z constantJ)

structure Chart where
  big : Bool
  i : ℕ
  f : List ℤ
  reciprocal : List ℤ
  pos : List ℤ
  angle : List ℤ
  dinv : ℕ
  jinv : ℕ

namespace Chart
variable (D : Chart)

def plan (d : ℕ) := Plan.ofList D.f D.reciprocal d

def dataAt {c : Plan} (big : Bool) (u : Elem c) : Shape (Elem c) :=
  if big then ⟨u.eval threeC,u,u.eval threeA,1⟩ else ⟨u,1,0,0⟩

def test : Bool :=
  let c := D.plan 1
  let u := Elem.series c 1 D.pos
  let z := Elem.series c 1 D.angle
  let p := dataAt D.big u
  let j := z.eval constantJ
  let k := (z.eval (turn D.i)).eval constantJ
  let den := p.c^7 * j
  decide ((locus D.big).length * quartic.length ≤ D.f.length) &&
    decide (D.f.length ≤ 8192) &&
    ((Elem.X c).derived D.f).unit D.dinv &&
    (u.monic (locus D.big)).vanish &&
    (z.monic quartic).vanish &&
    den.unit D.jinv &&
    (p.total^7 * k * (u+z)^9 - Elem.X c * den).vanish

variable {D} {c : Plan} {u : Elem c}

theorem dataAt_ok (h : Sound c x) (hu : Rep x u b) (big : Bool) :
    Rep x (dataAt big u).c (site big b).c ∧
    Rep x (dataAt big u).total (site big b).total := by
  cases big
  · exact ⟨hu,((hu.add (Rep.one x) h).add (Rep.zero x) h).add (Rep.zero x) h⟩
  · have hc := hu.eval threeC h
    exact ⟨hc,((hc.add hu h).add (hu.eval threeA h) h).add (Rep.one x) h⟩

omit [CharP K 29] in
theorem monic_size (l : List ℤ) :
    (monicVal (X : K[X]) l).Monic ∧ (monicVal (X : K[X]) l).natDegree = l.length := by
  induction l with
  | nil => simp [monicVal]
  | cons a l ih =>
    rw [monicVal,← C_eq_intCast,natDegree_C_add,natDegree_X_mul ih.1.ne_zero,ih.2]
    refine ⟨(monic_X.mul ih.1).add_of_right (degree_lt_degree ?_),rfl⟩
    rw [natDegree_C,natDegree_X_mul ih.1.ne_zero]
    omega

theorem spec (h : D.test = true) (hx : monicVal x D.f = 0) :
    eval x (derivative (monicVal (X : K[X]) D.f)) ≠ 0 ∧
    monicVal (val x D.pos) (locus D.big) = 0 ∧
    monicVal (val x D.angle) quartic = 0 ∧
    key D.big D.i (val x D.pos) (val x D.angle) = x := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_,hn⟩,hd⟩,hb⟩,hz⟩,hj⟩,hk⟩ := h
  have hc : Sound (D.plan 1) x :=
    sound_of_root D.reciprocal (by simpa using hn) hn (by simpa using hx)
  have hu := Rep.series (c := D.plan 1) x 1 D.pos
  have hv := Rep.series (c := D.plan 1) x 1 D.angle
  rw [pow_one] at hu hv
  obtain ⟨hr,ht⟩ := dataAt_ok hc hu D.big
  have he := (hr.pow 7 hc).mul (hv.eval constantJ hc) hc
  have hk' := ((ht.pow 7 hc).mul ((hv.eval (turn D.i) hc).eval constantJ hc) hc).mul
    ((hu.add hv hc).pow 9 hc) hc
  refine ⟨((Rep.X x).derived D.f hc).unit hc hd,(hu.monic _ hc).vanish hb,
    (hv.monic _ hc).vanish hz,?_⟩
  exact (div_eq_iff (he.unit hc hj)).mpr
    (sub_eq_zero.mp ((hk'.sub ((Rep.X x).mul he hc) hc).vanish hk))

theorem cover [IsAlgClosed K] (h : D.test = true)
    (hb : monicVal b (locus D.big) = 0) (hz : monicVal z quartic = 0) :
    let s := key D.big D.i b z
    monicVal s D.f = 0 ∧ val s D.pos = b ∧ val s D.angle = z := by
  have hm := monic_size (K := K) D.f
  have hu := monic_size (K := K) (locus D.big)
  have hv := monic_size (K := K) quartic
  have hn : (locus D.big).length * quartic.length ≤ D.f.length := by
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1
  have hh := Dense.triples (x := b) (y := z) (fun t : K => val t D.pos) (fun t => val t D.angle) (fun _ => 0)
    (fun b z _ => key D.big D.i b z) hm.1.ne_zero hu.1.ne_zero hv.1.ne_zero
    (X_ne_zero : (X : K[X]) ≠ 0)
    (by rw [hm.2,hu.2,hv.2,natDegree_X,mul_one]; exact hn)
    (by
      intro t ht
      rw [Check.Lanes.Quotient.monic_eval] at ht
      obtain ⟨hd,hu,hv,he⟩ := spec h ht
      rw [Check.Lanes.Quotient.monic_eval,Check.Lanes.Quotient.monic_eval,eval_X]
      exact ⟨hd,hu,hv,rfl,he⟩)
    (by rw [Check.Lanes.Quotient.monic_eval]; exact hb) (by rw [Check.Lanes.Quotient.monic_eval]; exact hz)
    (by rw [eval_X] : eval (0:K) X = 0)
  rw [Check.Lanes.Quotient.monic_eval] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2.1⟩

end Chart

end J2.Fourteen392.Place
