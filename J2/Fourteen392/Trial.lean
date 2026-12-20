module

public import J2.Fourteen392.CheckSystem

/-! # 用逆元见证核验主元乘积与末行非零 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Orbit360 Check.Horner Check.Packed Check.Lanes.Quotient


variable {K R : Type*} [Field K] {x : K} {c : Plan}

/-- 三个归一化因子、斜率因子在位置商中的逆、最后两次非零检验的见证。 -/
structure Trial where
  u : List ℤ
  y : List ℤ
  e : List ℤ
  d : Tri (List ℤ)
  pivots : ℕ
  last : ℕ

namespace Trial
variable (T : Trial) (D : Chart)

def unpack (d : Tri (List ℤ)) (c : Plan) : Tri (Elem c) :=
  ⟨Elem.series c 9 d.i,Elem.series c 9 d.j,Elem.series c 9 d.k⟩

def liftD (d : Tri (List ℤ)) (x : K) : Tri K :=
  ⟨val (x^9) d.i,val (x^9) d.j,val (x^9) d.k⟩

def test : Bool :=
  let c := D.plan 9
  let b := Elem.series c 9 D.pos
  let z := Elem.series c 9 D.angle
  let w := z.eval (turn D.i)
  let J := z.eval constantJ
  let p := Chart.dataAt D.big b
  let u := Elem.series c 9 T.u
  let h := u*p.total
  let y := Elem.series c 9 T.y
  let e := Elem.series c 9 T.e
  let η := Elem.X c*e
  let d := unpack T.d c
  let B := solve 8 (system p u z w h y η)
  decide (9*D.f.length ≤ 8192) &&
    (p.c*u-1).vanish && (h*y-1).vanish && ((b+z)*e-1).vanish &&
    isOne (checkDen D.big p d) && B.1.unit T.pivots &&
    (residueTest D.big p J d B.2).unit T.last

end Trial

end J2.Fourteen392.Place
