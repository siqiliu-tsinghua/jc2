module

public import J2.Good.Specialize
public import J2.TwoHundred.Seven.Normalize
public import J2.TwoHundred.Seven.Compatibility

/-! # Reduction of the four-row compatibility test at 29 -/

@[expose] public section
noncomputable section
open Polynomial IsLocalRing
namespace J2.TwoHundred.Seven

variable {K : Type*} [Field K] {f g p q t u : Polynomial K} {d c b κ : K}

structure Reduced (f g H : Polynomial K) : Prop where
  four : Good.Segment 4 3 16 f g
  five : Good.Segment 5 3 12 f H
  df : f.natDegree = 7
  dg : g.natDegree = 9
  dH : H.natDegree < 12
  compat : delta f H = 0

theorem Model.reduce [CharZero K] [IsAlgClosed K] (h : Model f g p q t u d c b κ) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 29 ∧
      ∃ F G H : Polynomial (AlgebraicClosure (ResidueField A)), Reduced F G H := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 29)
  let E := AlgebraicClosure (ResidueField A)
  let φ := (algebraMap (ResidueField A) E).comp (residue A)
  obtain ⟨f,g,p,q,t,u,k,h,hf,hg⟩ := h.normalized
  obtain ⟨H,hj,hh,hd⟩ := h.compatibility hf
  have he : GD.theta 4 3 f g = C (-k)*X^16 := by
    rw [GD.theta_eq,map_neg]
    push_cast
    linear_combination -X*h.corner
  obtain ⟨a,F,G,U,_,hF,_,hU,df,dg,du,h₁,h₂⟩ :=
    Good.specialize (p := 29) φ (by decide) (by decide) hf hg (neg_ne_zero.mpr h.kn) he
      (by rw [h.df,h.dg]) (by decide) (by rw [h.df,h.dg]; decide)
      hj (by omega) (by decide) (by decide)
  have hu : delta F U = 0 := by
    apply A.subtype_injective
    rw [← delta_map,hF,hU,delta_dilate,hd,zero_mul,map_zero]
  exact ⟨A,hA,_,_,_,h₁,h₂,df.trans h.df,dg.trans h.dg,du,by rw [delta_map,hu,map_zero]⟩

end J2.TwoHundred.Seven
