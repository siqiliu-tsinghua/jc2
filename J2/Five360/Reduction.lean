module

public import J2.GD.JetNonzero

/-! # Transfer of a fourth root and its square to the same residual field -/

@[expose] public section
noncomputable section
namespace J2.Five360
open Polynomial IsLocalRing
open scoped Classical

universe u

def Test : Prop :=
  ∀ {E : Type u} [Field E] [CharP E 53] {F G U : E[X]}, F.natDegree = 10 → G.natDegree = 12 →
    Good.Segment 5 4 22 F G → Good.Segment 1 4 4 F U → Good.Segment 2 4 7 F (U^2) →
      U.coeff 3 = 0 → (U^2).coeff 6 = 0 → False

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {A B f g l : K[X]} {z J : K}

omit [CharZero K] [IsAlgClosed K] in
theorem squared (hl : GD.Jet 1 4 7 f l) : GD.Jet 2 4 7 f (l^2) := by
  refine ⟨by decide,hl.base,by simp [hl.value],?_⟩
  have hx : GD.Agree 7 (l^4) f := by simpa only [GD.Agree,pow_one] using hl.agree
  rw [← pow_mul,mul_comm 2, pow_mul]
  exact hx.pow 2

theorem reduced (t : GD.Terminal 4 5 5 2 22 A B f g z J)
    (hl : GD.Jet 1 4 7 f l) (hl' : l.natDegree < 7)
    (h₃ : l.coeff 3 = 0) (h₆ : (l^2).coeff 6 = 0) (test : Test.{u}) : False := by
  obtain ⟨c,hc,he⟩ := t.bracket
  have hw := GD.theta_le 5 4 f g
  rw [he,natDegree_C_mul hc,natDegree_X_pow] at hw
  have := t.small.low
  have hh := t.large.low
  have df : f.natDegree = 10 := by omega
  have dg : g.natDegree = 12 := by omega
  obtain ⟨D,hD⟩ := Good.over_prime K (by decide : Nat.Prime 53)
  let E := AlgebraicClosure (ResidueField D)
  let φ := (algebraMap (ResidueField D) E).comp (residue D)
  obtain ⟨a,F,G,U,_,hF,_,hU,dF,dG,_,h₁,h₂⟩ :=
    Good.specialize (p := 53) φ (by decide) t.rp t.small.base t.large.base hc he
      (by omega) (by decide) (by rw [df,dg]; decide) hl hl' (by decide) (by decide)
  have hs : Good.Segment 2 4 7 f (l^2) :=
    ⟨t.small.base,by rw [Polynomial.coeff_zero_eq_eval_zero,(squared hl).value],(squared hl).theta_eq⟩
  have hU₂ : (U^2).map D.subtype = Good.dilate a (l^2) := by
    rw [Polynomial.map_pow,hU,map_pow]
  have hs' := hs.reduce φ hF hU₂
  rw [Polynomial.map_pow] at hs'
  apply test (dF.trans df) (dG.trans dg) h₁
    ⟨h₂.f0,h₂.g0,(pow_dvd_pow Polynomial.X (by decide : 4 ≤ 7)).trans h₂.gap⟩ hs'
  · have hu : U.coeff 3 = 0 := by
      apply D.subtype_injective
      rw [← Polynomial.coeff_map,hU,Good.coeff_dilate,h₃,zero_mul,map_zero]
    rw [Polynomial.coeff_map,hu,map_zero]
  have hu : (U^2).coeff 6 = 0 := by
    apply D.subtype_injective
    rw [← Polynomial.coeff_map,hU₂,Good.coeff_dilate,h₆,zero_mul,map_zero]
  rw [← Polynomial.map_pow,Polynomial.coeff_map,hu,map_zero]

end J2.Five360
