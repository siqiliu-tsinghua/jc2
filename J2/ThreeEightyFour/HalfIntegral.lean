module

public import J2.ThreeEightyFour.HalfCurve
public import J2.Good.JetReduction
public import J2.GD.Terminal
public import J2.GD.Jet.Truncate

/-! # The simultaneous restriction on four terminal coefficients in characteristic zero -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Good GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f g l A B U V T : K[X]} {a b c d u v : K}

variable {P Q s H : K[X]} {L : K}

theorem reduced_jet {E : Type*} [Field E] [CharP E 19] {F S : E[X]}
    (h₀ : S.coeff 0 = 1) (hr : Agree 16 (S^2) F) (hb : Bad S) : Bad (F^10) := by
  apply hb.of_agree
  have hx : X ∣ S-1 := by rw [X_dvd_iff,coeff_sub,h₀,coeff_one_zero,sub_self]
  have hw : Agree 19 (S^19) 1 := by
    have hg := pow_dvd_pow_of_dvd hx 19
    rw [sub_pow_char _,one_pow] at hg
    exact hg
  have he := (hw.lower (by decide : 16 ≤ 19)).mul (Agree.refl S)
  rw [one_mul,show S^19*S = (S^2)^10 by ring] at he
  exact he.symm.trans (hr.pow 10)

omit [CharZero K] [IsAlgClosed K] in
theorem degrees (t : Terminal 2 3 23 2 57 P Q f g u L) :
    f.natDegree = 23 ∧ g.natDegree = 34 := by
  obtain ⟨a,ha,he⟩ := t.bracket
  have hx := theta_le 3 2 f g
  rw [he,natDegree_C_mul ha,natDegree_X_pow] at hx
  have hf := t.small.low
  have hg := t.large.low
  constructor <;> omega

theorem terminal (t : Terminal 2 3 23 2 57 P Q f g u L) (r : Jet 1 2 16 f s)
    (m : Mark H) (q : Curve H a b)
    (h : Bend (a^2) b (s.coeff 12) (s.coeff 13) (s.coeff 14) (s.coeff 15)) : False := by
  obtain ⟨w,hw,dw⟩ := jet_truncate 1 (by decide : 0 < 2) (by decide : 0 < 16) r.base
  obtain ⟨R,hR⟩ := over_prime K (by decide : Nat.Prime 19)
  let E := AlgebraicClosure (IsLocalRing.ResidueField R)
  let φ := (algebraMap (IsLocalRing.ResidueField R) E).comp (IsLocalRing.residue R)
  obtain ⟨c,hc,he⟩ := t.bracket
  obtain ⟨df,dg⟩ := degrees t
  obtain ⟨j,F,G,Y,S,_,_,hs,hb,dF,dG,dH,hn,hd,h0,hr⟩ :=
    jet_reduction (n := 15) (by decide : 2 < 19) φ (by decide : 0 < 3) (by decide : 0 < 2)
      (by decide : 0 < 57) t.small.base t.large.base hc he (by rw [df]; decide) hw (by omega)
  rw [df,dg] at dH
  have hm : Model (F.map φ) (G.map φ) (Y.map φ) :=
    ⟨hb.map φ,reduce φ hb,dF.trans df.le,dG.trans dg.le,by omega,hn,hd⟩
  obtain ⟨d,A,B,hA,hB,hn',he'⟩ := m.rescale R φ q
  rw [r.unique hw 12 (by decide),r.unique hw 13 (by decide),r.unique hw 14 (by decide),
    r.unique hw 15 (by decide)] at h
  have hh : Bend A B (S.coeff 12) (S.coeff 13) (S.coeff 14) (S.coeff 15) := by
    apply Bend.pull R.subtype R.subtype_injective
    rw [hA,hB]
    simp only [← coeff_map,hs,coeff_dilate]
    exact h.scale d j
  apply hm.not_bad
  apply reduced_jet h0 hr
  have hb' := hh.map φ
  rw [he'] at hb'
  simpa only [Bad,coeff_map] using hb'.reduced hn'

end J2.ThreeEightyFour.Half
