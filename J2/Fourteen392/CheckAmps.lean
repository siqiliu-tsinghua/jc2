module

public import J2.Fourteen392.Amplitudes

/-! # 对末行消元做逐项商运算验证 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Orbit360 Check.Horner Check.Packed Check.Lanes.Quotient


variable {K R : Type*} [Field K] {x : K} {c : Plan}

structure OnTri (x : K) (Q : Tri (Elem c)) (q : Tri K) : Prop where
  i : Rep x Q.i q.i
  j : Rep x Q.j q.j
  k : Rep x Q.k q.k

structure OnShape (x : K) (P : Shape (Elem c)) (p : Shape K) : Prop where
  c : Rep x P.c p.c
  b : Rep x P.b p.b
  a : Rep x P.a p.a
  e : Rep x P.e p.e

macro "rep_arith" : tactic => `(tactic|
  with_reducible
   repeat' first
    | assumption
    | apply Rep.nat
    | apply Rep.mul
    | apply Rep.sub
    | apply Rep.add
    | apply Rep.neg
    | apply Rep.pow)

variable [CharP K 29] {P : Shape (Elem c)} {p : Shape K} {Q V : Tri (Elem c)} {q v : Tri K}
    {A : Elem c} {a : K} {W : Row (Elem c)} {w : Row K}

theorem OnTri.scale (hv : OnTri x V v) (ha : Rep x A a) (h : Sound c x) :
    OnTri x (Tri.scale A V) (Tri.scale a v) :=
  ⟨ha.mul hv.i h,ha.mul hv.j h,ha.mul hv.k h⟩

theorem OnShape.shift (hp : OnShape x P p) (hv : OnTri x V v) (h : Sound c x) :
    OnTri x (Tri.shift P V) (Tri.shift p v) :=
  ⟨((hp.c.mul hv.k h).neg h),hv.i.sub (hp.b.mul hv.k h) h,hv.j.sub (hp.a.mul hv.k h) h⟩

theorem OnShape.product (hp : OnShape x P p) (hq : OnTri x Q q) (hv : OnTri x V v)
    (h : Sound c x) : OnTri x (Tri.product P Q V) (Tri.product p q v) := by
  have hw := hp.shift hv h
  have hu := hp.shift hw h
  obtain ⟨hvi,hvj,hvk⟩ := hv
  obtain ⟨hwi,hwj,hwk⟩ := hw
  obtain ⟨hui,huj,huk⟩ := hu
  obtain ⟨hqi,hqj,hqk⟩ := hq
  constructor <;> simp only [Tri.product] <;> rep_arith

theorem OnShape.fourth (hp : OnShape x P p) (hv : OnTri x V v) (h : Sound c x) :
    OnTri x (Tri.fourth P V) (Tri.fourth p v) :=
  hp.product (hp.product hv hv h) (hp.product hv hv h) h

theorem OnShape.symm (hp : OnShape x P p) (hv : OnTri x V v) (h : Sound c x) :
    OnTri x (Tri.symm P V) (Tri.symm p v) := by
  have hw := hp.shift hv h
  have hu := hp.shift hw h
  obtain ⟨hvi,hvj,hvk⟩ := hv
  obtain ⟨hwi,hwj,hwk⟩ := hw
  obtain ⟨hui,huj,huk⟩ := hu
  constructor <;> simp only [Tri.symm] <;> rep_arith

theorem OnTri.obstruction_ok (hv : OnTri x V v) (ha : Rep x A a) (h : Sound c x) :
    Rep x (obstruction A V) (obstruction a v) := by
  obtain ⟨hvi,hvj,hvk⟩ := hv
  simp only [obstruction]
  rep_arith

theorem OnShape.shiftAdd (hp : OnShape x P p) (ha : Rep x A a) (hv : OnTri x V v)
    (h : Sound c x) : OnTri x (Tri.shiftAdd P A V) (Tri.shiftAdd p a v) := by
  have hw := hp.shift hv h
  exact ⟨ha.add hw.i h,hw.j,hw.k⟩

theorem OnShape.weight_ok (hp : OnShape x P p) (hw : OnRow x W w) (h : Sound c x) :
    OnTri x (weight3 P W) (weight3 p w) := by
  have hv : OnTri x (⟨W 3,W 4,W 5⟩) (⟨w 3,w 4,w 5⟩) := ⟨hw 3,hw 4,hw 5⟩
  exact hp.shiftAdd (hw 1) (hp.shiftAdd (hw 2) hv h) h

theorem OnShape.den (hp : OnShape x P p) (hv : OnTri x V v) (h : Sound c x)
    (big : Bool) : OnTri x (checkDen big P V) (checkDen big p v) := by
  cases big
  · refine ⟨?_,Rep.nat x 0,Rep.nat x 0⟩
    exact ((((hp.c.mul (hp.c.add (Rep.nat x 1) h) h).pow 4 h).mul hv.i h))
  · have ht : OnTri x (⟨num 0,-num 1,num 1⟩ : Tri (Elem c)) ⟨num 0,-num 1,num 1⟩ :=
      ⟨Rep.nat x 0,(Rep.nat x 1).neg h,Rep.nat x 1⟩
    have hs : OnTri x (⟨P.b,num 2*P.a,num 3⟩) ⟨p.b,num 2*p.a,num 3⟩ :=
      ⟨hp.b,(Rep.nat x 2).mul hp.a h,Rep.nat x 3⟩
    exact hp.product (hp.product (hp.fourth ht h) hs h) hv h

theorem OnShape.residue (hp : OnShape x P p) (ha : Rep x A a) (hv : OnTri x V v)
    (hw : OnRow x W w) (h : Sound c x) (big : Bool) :
    Rep x (residueTest big P A V W) (residueTest big p a v w) := by
  have hf : Rep x (fac P A) (fac p a) := ((Rep.nat x 12).mul ha h).mul (hp.c.pow 4 h) h
  cases big <;> simp only [residueTest,Bool.false_eq_true,ite_false,ite_true]
  · have hq : Rep x (weight W (-P.c)) (weight w (-p.c)) := by
      have hn := hp.c.neg h
      simp only [weight]
      unfold OnRow at hw
      with_reducible repeat' first | assumption | apply hw | apply Rep.add | apply Rep.mul
    exact (((hw 0).neg h).pow 3 h).sub ((hf.mul (hv.i.pow 4 h) h).mul (hq.pow 3 h) h) h
  · have ht := hp.weight_ok hw h
    have hg : OnTri x (Tri.cube P (weight3 P W)) (Tri.cube p (weight3 p w)) := by
      unfold Tri.cube
      exact hp.product ht (hp.product ht ht h) h
    have hr : OnTri x (amplitudes P A V W) (amplitudes p a v w) := by
      unfold amplitudes
      exact (hp.product (hp.fourth hv h) hg h).scale hf h
    exact (hp.symm hr h).obstruction_ok ((hw 0).neg h) h

def isOne (Q : Tri (Elem c)) := (Q.i-1).vanish && Q.j.vanish && Q.k.vanish

theorem OnTri.one (hq : OnTri x Q q) (h : Sound c x) (he : isOne Q = true) : q = ⟨1,0,0⟩ := by
  simp only [isOne,Bool.and_eq_true] at he
  exact Tri.mk.injEq .. |>.mpr ⟨sub_eq_zero.mp ((hq.i.sub (Rep.one x) h).vanish he.1.1),
    hq.j.vanish he.1.2,hq.k.vanish he.2⟩

end J2.Fourteen392.Place
