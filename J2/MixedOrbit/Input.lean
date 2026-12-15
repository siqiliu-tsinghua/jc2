module

public import J2.MixedOrbit.Regular
public import J2.CubicOrbit.Special

/-! # A characteristic-zero solution gives a nonzero family over a root of the separating polynomial -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour

variable {K : Type*} [Field K] {H f g u v h N M T : K[X]} {z J r a b c d k w t : K}
variable {o i : Fixed K} {s : Family K} {m : Moving K} {p : K}

open Good IsLocalRing

variable {O : ValuationSubring K} {S : Family (ResidueField O)} {z' : ResidueField O}
    {o' i' : Fixed (ResidueField O)} {m' : Moving (ResidueField O)}

open J2.Dense Data

def Candidate (x : K) (s : Family K) := Equations (val x mu) (Data.outer x) (Data.inner x) s

variable [CharP (ResidueField O) 61]

theorem reduce_ninth (hz : Check.Horner.val z ninth = 0) :
    ∃ z', Red O z z' ∧ Check.Horner.val z' ninth = 0 := by
  apply Check.Horner.reduce_root hz
  norm_num [Check.Horner.val,ninth]
  change (111435:ResidueField O) ≠ 0
  simpa using CubicOrbit.nat_ne (K := ResidueField O) (i := 111435) (by decide)

theorem fixed {p' : ResidueField O} (g : ChartAt z p o m s)
    (hz : Red O z z') (hp : Red O p p') (hw : Red O o.shape o'.shape)
    (he : Regular z' p' o') : FixedRed O o o' := by
  have h₁ : (144:ResidueField O) ≠ 0 :=
    by simpa using CubicOrbit.nat_ne (K := ResidueField O) (i := 144) (by decide)
  have h₂ : (126:ResidueField O) ≠ 0 :=
    by simpa using CubicOrbit.nat_ne (K := ResidueField O) (i := 126) (by decide)
  have h₃ : (108:ResidueField O) ≠ 0 :=
    by simpa using CubicOrbit.nat_ne (K := ResidueField O) (i := 108) (by decide)
  obtain ⟨hr,ha,hc⟩ := g.head.base.lift he.2.1 (read_top (red_lead hz) hp)
    (mul_ne_zero h₁ he.1) (mul_ne_zero h₂ he.1) (mul_ne_zero h₃ he.1)
  exact ⟨hr,ha,hc,hw⟩

theorem specialize [IsAlgClosed K] (hz : Check.Horner.val z ninth = 0)
    (g : Equations z o i s) (hk : s.outer.k = 1) :
    ∃ (x : ResidueField O) (S : Family (ResidueField O)),
      val x modulus = 0 ∧ Candidate x S ∧ ¬S.Vanish := by
  obtain ⟨z',hz',hh⟩ := reduce_ninth (O := O) hz
  obtain ⟨a',ha',ha⟩ := CubicOrbit.reduce_quartic (O := O) g.outer.head.angle
  obtain ⟨b',hb',hb⟩ := CubicOrbit.reduce_quartic (O := O) g.inner.head.angle
  obtain ⟨x,hx,rfl,rfl,rfl⟩ := Data.cover hh ha hb
  obtain ⟨go,gi⟩ := Data.regular hx
  have ho := fixed g.outer hz' (Red.one O) (o' := Data.outer x) ha' go
  have hi := fixed g.inner hz' (Red.zero O) (o' := Data.inner x) hb' gi
  obtain ⟨l,S,hs,hn⟩ := lift O s hk
  exact ⟨x,S,hx,(g.weight l).transfer hs hz' ho hi go gi,hn⟩

end J2.MixedOrbit
