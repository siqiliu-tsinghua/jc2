module

public import J2.Good.Specialize
public import J2.ThreeFives.Minor

/-! # Retaining the highest degree in characteristic seventy-one -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial IsLocalRing

variable {K : Type*} [Field K] {f g : Polynomial K} {J : K}

structure Reduced (f g H : Polynomial K) : Prop where
  four : Good.Segment 4 3 17 f g
  five : Good.Segment 5 3 13 f H
  df : f.natDegree = 7
  dg : g.natDegree = 10
  dH : H.natDegree < 13
  compat : delta f H = 0

theorem Case.reduce [CharZero K] [IsAlgClosed K] (h : Case 3 4 f g J) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 71 ∧
      ∃ F G H : Polynomial (AlgebraicClosure (ResidueField A)), Reduced F G H := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 71)
  let E := AlgebraicClosure (ResidueField A)
  let φ := (algebraMap (ResidueField A) E).comp (residue A)
  obtain ⟨H,hj,hh,hd⟩ := h.compatibility
  obtain ⟨hdg,ht⟩ := h.degrees
  obtain ⟨a,F,G,U,_,hF,_,hU,df,dg,du,h₁,h₂⟩ :=
    Good.specialize (p := 71) φ (by decide) (by decide) h.f0 h.g0 h.jn h.equation
      hdg (by decide) (by omega) hj hh (by decide) (by decide)
  have hu : delta F U = 0 := by
    apply A.subtype_injective
    rw [← delta_map,hF,hU,delta_dilate,hd,zero_mul,map_zero]
  exact ⟨A,hA,_,_,_,h₁,h₂,by omega,by omega,du,by rw [delta_map,hu,map_zero]⟩

end J2.ThreeFives
