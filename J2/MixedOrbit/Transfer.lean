module

public import J2.MixedOrbit.Family
public import J2.OuterFour.Transfer

/-! # Specialize all three primitive and diagonal equations in a shared residue field -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour

variable {K : Type*} [Field K] {H f g u v h N M T : K[X]} {z J r a b c d k w t : K}
variable {o i : Fixed K} {s : Family K} {m : Moving K} {p : K}

open Good IsLocalRing

variable {O : ValuationSubring K} {S : Family (ResidueField O)} {z' : ResidueField O}
    {o' i' : Fixed (ResidueField O)} {m' : Moving (ResidueField O)}

structure FixedRed (O : ValuationSubring K) (o : Fixed K) (o' : Fixed (ResidueField O)) : Prop where
  rate : Red O o.rate o'.rate
  accel : Red O o.accel o'.accel
  third : Red O o.third o'.third
  shape : Red O o.shape o'.shape

def Regular (z p : K) (o : Fixed K) : Prop :=
  top p (lead z) 0 ≠ 0 ∧ Base (top p (lead z)) o.rate o.accel o.third ∧ quartic o.shape = 0

theorem red_lead (hz : Red O z z') : RedPoly O (lead z) (lead z') :=
  ((((RedPoly.var O).sub (RedPoly.one O)).pow 4).mul ((RedPoly.var O).pow 2)).mul
    ((RedPoly.var O).sub hz.const)

theorem Reduction.quad (hs : Reduction O s S) (hz : Red O z z') :
    RedPoly O (s.quad z) (S.quad z') :=
  (((RedPoly.var O).mul (((RedPoly.var O).sub (RedPoly.one O)).pow 2)).mul
    ((RedPoly.var O).sub hz.const)).mul hs.rest

theorem red_last {p' : ResidueField O} (hs : Reduction O s S)
    (hz : Red O z z') (hp : Red O p p') (j : ℕ) :
    Red O ((atRoot p (OuterFour.row (lead z) s.lin (s.quad z) s.cubic 3)).coeff j)
      ((atRoot p' (OuterFour.row (lead z') S.lin (S.quad z') S.cubic 3)).coeff j) := by
  have hu := (RedPoly.var O).mul (double_red hs.lin)
  have hv := double_red (hs.quad hz)
  have hh := double_red hs.cubic
  have he := ((hu.pow 3).add (((RedPoly.ofNat O 6).mul hu).mul hv)).add
    (((RedPoly.ofNat O 3).mul (RedPoly.var O)).mul hh)
  exact (he.comp ((RedPoly.var O).add hp.const)).coeff j

theorem ChartAt.transfer {p' : ResidueField O} (g : ChartAt z p o m s)
    (hs : Reduction O s S) (hz : Red O z z') (hp : Red O p p')
    (ho : FixedRed O o o') (hm : Motion O m m') (he : Regular z' p' o') :
    ChartAt z' p' o' m' S := by
  have Z := read_top (red_lead hz) hp
  have U := read_second (red_lead hz) hs.lin (hs.quad hz) hp
  have Y (j : ℕ) : Red O (last p (lead z) s.lin (s.quad z) s.cubic j)
      (last p' (lead z') S.lin (S.quad z') S.cubic j) := red_last hs hz hp (3+j)
  have hq : Red O (beta o.shape) (beta o'.shape) :=
    ((Red.ofNat O 23).add ((Red.ofNat O 42).mul ho.shape)).add
      ((Red.ofNat O 30).mul (ho.shape.pow 2))
  refine ⟨g.head.transfer (red_lead hz) hs.lin (hs.quad hz) hp ho.rate ho.accel hm.b ho.third
    hm.d hm.k ho.shape he.2.1 he.2.2,
    fun j hj => (red_last hs hz hp j).eq (Red.zero O) (g.low j hj),?_,?_,?_,?_⟩
  · exact ((Red.ofNat O 11).mul (Y 0)).eq (((Z 0).mul (hm.k.pow 3)).mul hq) g.tail.zero
  · exact (Y 1).eq ((ho.rate.mul (Red.ofNat O 27)).mul (Y 0)) g.tail.one
  · exact ((Red.ofNat O 2).mul (Y 2)).eq ((((ho.rate.mul (Red.ofNat O 42)).mul (Y 1)).add
      ((ho.accel.mul (Red.ofNat O 18)).mul (Y 0))).add ((hm.b.mul (Red.ofNat O 6)).mul (U 0))) g.tail.two
  exact ((Red.ofNat O 3).mul (Y 3)).eq
    ((((((ho.rate.mul (Red.ofNat O 57)).mul (Y 2)).add ((ho.accel.mul (Red.ofNat O 33)).mul (Y 1))).add
      ((hm.b.mul (Red.ofNat O 7)).mul (U 1))).add ((ho.third.mul (Red.ofNat O 9)).mul (Y 0))).add
        ((hm.d.mul (Red.ofNat O 60)).mul (U 0))) g.tail.three

theorem Equations.transfer (g : Equations z o i s) (hs : Reduction O s S)
    (hz : Red O z z') (ho : FixedRed O o o') (hi : FixedRed O i i')
    (go : Regular z' 1 o') (gi : Regular z' 0 i') : Equations z' o' i' S := by
  have hf := red_lead hz
  have hv := hs.quad hz
  have hp := hs.outer
  refine ⟨g.basic.transfer hf hs.lin hv hs.first hs.second hs.time ho.rate ho.accel hp.b
      ho.third hp.d hp.k ho.shape go.2.1 go.2.2,
    g.outer.transfer hs hz (Red.one O) ho hp go,
    g.inner.transfer hs hz (Red.zero O) hi hs.inner gi,hs.rest.degree g.dr,
    hs.cubic.degree g.dh,hs.third.degree g.dn,?_,?_,(hs.cubic.eval hz).eq (Red.zero O) g.simple⟩
  · exact ((hf.mul hs.third.deriv).sub (((RedPoly.ofNat O 4).mul hf.deriv).mul hs.third)).eq
      (hf.mul ((((RedPoly.var O).mul (hs.lin.pow 3)).neg.add
        (((RedPoly.ofNat O 2).mul hs.lin).mul hv)).sub hs.cubic)) g.third
  exact (hs.cubic.add (((hs.time.const.pow 2).mul (hf.pow 2)).mul hs.lin.deriv)).degree g.tail

end J2.MixedOrbit
