module

public import J2.DoubleSeven.Interpolate
public import J2.DoubleSeven.Specialize

/-! # Signed angular values and specialization of the common quartic test -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

open TwoTwentyEight TwoTwentyEight.Angular Good IsLocalRing

namespace Tag

def Compatible (v : Tag) (j : Fin 5) (K : Type*) [Field K] : Prop :=
  ((mark j).z:K) ≠ 0 ∧ (v.l:K) ≠ 0 ∧ (v.D:K) ≠ 0 ∧
  (v.R:K)*(mark j).z = (mark j).l6 ∧ (v.S:K)*(mark j).z = (mark j).l7 ∧
  (v.l:K)^2 = (v.R:K)^2-v.S ∧
  (v.D:K)*((mark j).z:K)^5 = (mark j).p7*((mark j).q10:K)*(v.l:K)^8 ∧
  d₁ (v.R:K) v.S ≠ 0 ∧ 24*d₂ (v.R:K) v.S*v.l ≠ 0 ∧
  v.Fits (0:K) ∧ v.Fits (1:K) ∧ v.Fits (-1:K)

variable {K L : Type*} [Field K] [Field L] {v : Tag} {j : Fin 5}

instance [DecidableEq K] : Decidable (v.Compatible j K) := by
  unfold Compatible
  infer_instance

theorem Compatible.map (f : K →+* L) (h : v.Compatible j K) : v.Compatible j L := by
  obtain ⟨z,l,d,p,q,s,u,a,b,r,t,w⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using f.injective.ne z
  · simpa using f.injective.ne l
  · simpa using f.injective.ne d
  · simpa using congrArg f p
  · simpa using congrArg f q
  · simpa using congrArg f s
  · simpa using congrArg f u
  · simpa [d₁,map_ofNat] using f.injective.ne a
  · simpa [d₂,map_ofNat] using f.injective.ne b
  · simpa only [map_zero] using r.map f
  · simpa only [map_one] using t.map f
  · simpa only [map_neg,map_one] using w.map f

end Tag

/-- A signed angle with a unit source invariant and a quadratic test
valid for all finite values of the ratio. -/
structure Signed {K : Type*} [Field K] (U : ValuationSubring K) (v : Tag)
    (R S α D : K) : Prop where
  first : Red U R v.R
  second : Red U S v.S
  phase : Red U (R-α) v.l
  invariant : Red U D v.D
  unit : (v.D : ResidueField U) ≠ 0
  simple : (v.l : ResidueField U) ≠ 0
  slope : d₁ (v.R:ResidueField U) v.S ≠ 0
  quad : 24*d₂ (v.R:ResidueField U) v.S*v.l ≠ 0
  solves : ∀ x : ResidueField U, v.Fits x

theorem Signed.read {K : Type*} [Field K] {U : ValuationSubring K} {v : Tag}
    {R S α D β γ t w a b x : K} {x' : ResidueField U}
    (s : Signed U v R S α D) (h : System R S (1-x) α β γ t w a b)
    (hx : Red U x x') (h₂ : (2:ResidueField U) ≠ 0) :
    Red U ((γ-6*β+12*α)/(R-α)) (v.phi x') := by
  have ha := s.first.sub s.phase
  rw [sub_sub_cancel] at ha
  exact (h.solve (s.phase.ne s.simple)).specialize (s.solves x') s.first s.second ha
    ((Red.one _).sub hx) h₂ s.slope (by rw [sub_sub_cancel]; exact s.quad)

end J2.DoubleSeven
