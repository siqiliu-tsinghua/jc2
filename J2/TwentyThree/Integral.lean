module

public import J2.TwentyThree.Reduced
public import J2.Good.JetReduction
public import J2.GD.Terminal
public import J2.GD.Jet.Truncate

/-! # Two nonvanishing conditions for the characteristic-zero square root -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial GD Good

variable {K E : Type*} [Field K] [Field E] {P Q f g s : K[X]} {u L : K}

theorem lift_both {R : ValuationSubring K} (φ : R →+* E) {S : Polynomial R}
    {a : K} (hs : S.map R.subtype = Good.dilate a s) (ht : Both (S.map φ)) :
    Both s := by
  constructor
  · intro he
    have hw : S.coeff 8 = 0 := by
      apply R.subtype_injective
      rw [← coeff_map,hs,coeff_dilate,he,zero_mul,map_zero]
    exact ht.1 (by rw [coeff_map,hw,map_zero])
  · intro he
    have hw : 5*S.coeff 8*S.coeff 10 = 6*S.coeff 9^2 := by
      apply R.subtype_injective
      simp only [map_mul,map_pow,map_ofNat,← coeff_map,hs,coeff_dilate]
      linear_combination a^18*he
    apply ht.2
    simpa only [map_mul,map_pow,map_ofNat,coeff_map] using congrArg φ hw

theorem degrees (t : Terminal 2 3 23 3 38 P Q f g u L) :
    f.natDegree = 15 ∧ g.natDegree = 23 := by
  obtain ⟨a,ha,he⟩ := t.bracket
  have hx := theta_le 3 2 f g
  rw [he,natDegree_C_mul ha,natDegree_X_pow] at hx
  have hf := t.small.low
  have hg := t.large.low
  constructor <;> omega

theorem both [CharZero K] [IsAlgClosed K] (t : Terminal 2 3 23 3 38 P Q f g u L)
    (r : Jet 1 2 11 f s) : Both s := by
  obtain ⟨w,hw,dw⟩ := jet_truncate 1 (by decide : 0 < 2) (by decide : 0 < 11) r.base
  obtain ⟨R,hR⟩ := over_prime K (by decide : Nat.Prime 19)
  let E := AlgebraicClosure (IsLocalRing.ResidueField R)
  let φ := (algebraMap (IsLocalRing.ResidueField R) E).comp (IsLocalRing.residue R)
  obtain ⟨c,hc,he⟩ := t.bracket
  obtain ⟨df,dg⟩ := degrees t
  obtain ⟨a,F,G,H,S,_,_,hs,hb,dF,dG,dH,hn,hd,h0,hr⟩ :=
    jet_reduction (n := 10) (by decide : 2 < 19) φ (by decide : 0 < 3) (by decide : 0 < 2)
      (by decide : 0 < 38) t.small.base t.large.base hc he (by rw [df]; decide) hw (by omega)
  rw [df,dg] at dH
  have hm : Model (F.map φ) (G.map φ) (H.map φ) :=
    ⟨hb.map φ,divided φ hb,dF.trans df.le,dG.trans dg.le,by omega,hn,hd⟩
  obtain ⟨A,B,q⟩ := hm.quadratics
  have hh := lift_both φ hs (q.check h0 hr)
  unfold Both
  rw [r.unique hw 8 (by decide),r.unique hw 9 (by decide),r.unique hw 10 (by decide)]
  exact hh

end J2.TwentyThree
