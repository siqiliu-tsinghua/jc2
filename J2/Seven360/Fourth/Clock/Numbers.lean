module

public import J2.Seven360.Fourth.Clock.Table
public import J2.TwoTwentyEight.Marks

/-! # Arithmetic of the normalized endpoint derivatives -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Clock

open Check Check.Packed

variable {K : Type*} [Field K] {t u v : K} {n w : ℕ}


open TwoTwentyEight.Angular

structure Sample (K : Type*) where
  k : K
  ν : K
  D : K
  F : K

def Sample.H (s : Sample K) := 22*s.D+7*s.F
def Sample.B (s : Sample K) := 24*s.D+23*s.F

def Sample.ok (s : Sample K) : Prop :=
  s.k ≠ 0 ∧ s.ν ≠ 0 ∧ s.D ≠ 0 ∧ s.H ≠ 0

def fromMark (K : Type*) [Field K] (i : Fin 5) : Sample K :=
  let x := mark i
  ⟨x.z,(x.p7:K)*x.q10,(x.z:K)*x.l7-(x.l6:K)^2,(x.z:K)*((x.l6:K)-x.l7)⟩

section

local instance : Fact (Nat.Prime 5189) := ⟨TwoTwentyEight.ClockSystem.split_prime⟩

abbrev L := ZMod 5189

instance dec_ok (s : Sample L) : Decidable s.ok :=
  by unfold Sample.ok; infer_instance

def Test (s t : Sample K) (d : Data) : Prop :=
  (d.r:K)*t.ν*s.D^2 = -s.ν*t.D^2 ∧
  (d.w:K)*t.D^5*s.ν^2 = s.D^5*t.ν^2 ∧
  s.H*d.l = -(s.H+s.B) ∧
  s.H*s.k*d.a = 13*s.F*t.k*d.r ∧
  t.H*d.b = -(t.H+t.B)*d.r ∧
  t.H*t.k*d.c*d.w = 13*t.F*s.k

instance dec_test (s t : Sample L) (d : Data) : Decidable (Test s t d) :=
  by unfold Test; infer_instance

theorem marks_ok [CharP K 5189] (i : Fin 5) : (fromMark K i).ok := by
  let φ := ZMod.castHom (dvd_refl 5189) K
  have h : (fromMark L i).ok := (by decide +kernel : ∀ j, (fromMark L j).ok) i
  obtain ⟨ha,hb,hc,hd⟩ := h
  have f {x : L} := (map_ne_zero_iff φ φ.injective (x := x))
  simpa [map_ofNat,Sample.ok,Sample.H,fromMark] using
    And.intro (f.mpr ha) (And.intro (f.mpr hb) (And.intro (f.mpr hc) (f.mpr hd)))

set_option maxHeartbeats 1200000 in
theorem tests_ok [CharP K 5189] (i j : Fin 5) :
    Test (fromMark K i) (fromMark K j) (data i j) := by
  let φ := ZMod.castHom (dvd_refl 5189) K
  have h := (by decide +kernel : ∀ i j, Test (fromMark L i) (fromMark L j) (data i j)) i j
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  simpa [map_ofNat,Test,Sample.H,Sample.B,fromMark] using
    And.intro (congrArg φ ha) (And.intro (congrArg φ hb)
      (And.intro (congrArg φ hc) (And.intro (congrArg φ hd)
        (And.intro (congrArg φ he) (congrArg φ hf)))))

end

end Clock

end Fourth

end J2.Seven360
