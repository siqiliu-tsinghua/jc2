module

public import J2.ElevenThird.Project
public import J2.ElevenThird.Model

/-! # Simultaneous reduction of the cubic source and the integral solution -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}

variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O


variable {A' B' p' N' H' f' : Polynomial (ResidueField O)} {c' d' : ResidueField O}

theorem reflect_reduce (O : ValuationSubring K) (n : ℕ) (F : Polynomial O) :
    RedPoly O (reflect n (F.map O.subtype)) (reflect n (F.map (residue O))) :=
  ⟨reflect n F,by rw [reflect_map],by rw [reflect_map]⟩

theorem radial_reduce (h : RedPoly O f f') : RedPoly O (GD.radial f) (GD.radial f') :=
  (RedPoly.var O).mul h.deriv

theorem target_reduce (ha : RedPoly O A A') (hp : RedPoly O p p')
    (hn : RedPoly O N N') (hh : RedPoly O H H') (hc : Red O c c') (hd : Red O d d') :
    RedPoly O (target A p N H c d) (target A' p' N' H' c' d') := by
  have hx := RedPoly.var O
  have h₁ : RedPoly O (double p N) (double p' N') :=
    (((RedPoly.ofNat O 7).mul hn).mul (radial_reduce hp)).sub
      (((RedPoly.ofNat O 2).mul (radial_reduce hn)).mul hp)
  have h₂ : RedPoly O (correction A H) (correction A' H') :=
    (RedPoly.ofNat O 7).mul (ha.theta hh 2 1)
  have hv : RedPoly O (delta A p c) (delta A' p' c') := hp.add (hc.const.mul ha.deriv)
  have ho {g : K[X]} {g' : Polynomial (ResidueField O)} (h : RedPoly O g g') :
      RedPoly O (offset g) (offset g') :=
    (radial_reduce h).sub ((RedPoly.ofNat O 3).mul h)
  have hg := h₁.add ((RedPoly.ofNat O 3).mul h₂)
  have hz : RedPoly O (lift N (double p N+3*correction A H))
      (lift N' (double p' N'+3*correction A' H')) :=
    (((RedPoly.ofNat O 7).mul hn).mul (ho hg)).sub ((radial_reduce hn).mul hg)
  have hl : RedPoly O (lower A p N H c d) (lower A' p' N' H' c' d') := by
    unfold lower
    exact (h₁.add h₂).add (((RedPoly.ofNat O 7).mul (hx.pow 3)).mul
      (((((RedPoly.ofNat O 2).mul hc.const).mul hp.deriv).add
      (((RedPoly.ofNat O 2).mul hd.const).mul ha.deriv)).add
      ((hc.const.pow 2).mul ha.deriv.deriv)))
  have hu : RedPoly O (upper A p N H c d) (upper A' p' N' H' c' d') := by
    unfold upper
    refine (hz.add ((((RedPoly.ofNat O 21).mul hc.const).mul (hx.pow 2)).mul
      (ho (h₁.add h₂)))).add (((RedPoly.ofNat O 49).mul (hx.pow 6)).mul ?_)
    exact (((((RedPoly.ofNat O 6).mul hd.const).mul hp.deriv).add
      (((RedPoly.ofNat O 3).mul (hc.const.pow 2)).mul hp.deriv.deriv)).add
      ((((RedPoly.ofNat O 6).mul hc.const).mul hd.const).mul ha.deriv.deriv)).add
      ((hc.const.pow 3).mul ha.deriv.deriv.deriv)
  exact ((((RedPoly.ofNat O 9).mul (ha.pow 2)).mul hu).sub
    (((((RedPoly.ofNat O 63).mul (hx.pow 3)).mul ha).mul hv).mul hl)).add
    (((RedPoly.ofNat O 196).mul (hx.pow 6)).mul (hv.pow 3))

def Necessary (f p N H : K[X]) (c d : K) :=
  (reflect 12 f).natDegree = 12 ∧ ∃ B : K[X], B.natDegree = 20 ∧
    Source (reflect 12 f) B
      (5*target (reflect 12 f) (reflect 12 p) (reflect 28 N) (reflect 28 H) c d)

theorem reduce [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 29]
    (s : Setup O) (h : Compatible s) :
    Necessary (s.f.map red) (s.p.map red) (s.N.map red) (s.W.map red) (red s.c) (red s.d) := by
  have hf := reflect_reduce O 12 s.f
  have hg := reflect_reduce O 20 s.g
  have hp := reflect_reduce O 12 s.p
  have hn := reflect_reduce O 28 s.N
  have hw := reflect_reduce O 28 s.W
  have ha := rev_unit (s.pure.df.le.trans (by decide : 11 ≤ 12)) s.pure.f0
  have hb := rev_unit (s.pure.dg.le.trans (by decide : 18 ≤ 20)) s.pure.g0
  have hs := from_condition h ha.1
    (rev_le (natDegree_map_le.trans s.system.dp))
    (rev_le (natDegree_map_le.trans (s.system.dn.trans (by decide))))
    (rev_le (natDegree_map_le.trans (s.system.dw.trans (by decide))))
    hb.1 hb.2 (rev_div s.pure.dg.le (by decide)) (pure_angle s.pure)
  have ha' := rev_unit (natDegree_map_le.trans (s.system.df.trans (by decide : 11 ≤ 12)) :
    (s.f.map red).natDegree ≤ 12) (by rw [coeff_map,s.system.f0,map_one])
  have hb' := rev_unit ((show RedPoly O (s.g.map O.subtype) (s.g.map red) from
    ⟨s.g,rfl,rfl⟩).degree (s.pure.dg.le.trans (by decide : 18 ≤ 20)))
    (by
      have ht := s.pure.g0
      rw [coeff_map,← map_one O.subtype] at ht
      rw [coeff_map,O.subtype_injective ht,map_one])
  exact ⟨ha'.1,_,hb'.1,hs.reduce hf hg ((RedPoly.ofNat O 5).mul
    (target_reduce hf hp hn hw (show Red O (O.subtype s.c) (red s.c) from ⟨s.c,rfl,rfl⟩)
      ⟨s.d,rfl,rfl⟩)) ha'.1 hb'.1⟩

end J2.ElevenThird
