module

public import J2.Seventeen.Model
public import J2.Seventeen.Bounds
public import J2.Good.JetReduction

/-! # Integral normalization of the two powers and the short square root -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Good GD

variable {K E : Type*} [Field K] [Field E] {f g s P Q : K[X]} {u L : K} {n : ℕ}
    {R : ValuationSubring K}

theorem reduce [CharZero K] [IsAlgClosed K] [CharP E 7] [IsAlgClosed E]
    (φ : R →+* E) (t : Terminal 2 3 17 3 28 P Q f g u L)
    (r : Jet 1 2 (n+1) f s) (ds : s.natDegree ≤ n) :
    ∃ (a : K) (F S : Polynomial R) (G H A B : E[X]), a ≠ 0 ∧
      F.map R.subtype = dilate a f ∧ S.map R.subtype = dilate a s ∧
      Quartics (F.map φ) G H A B ∧ (S.map φ).coeff 0 = 1 ∧
      Agree (n+1) ((S.map φ)^2) (F.map φ) := by
  obtain ⟨c,hc,he⟩ := t.bracket
  have p := pair t
  obtain ⟨a,F,G,H,S,ha,hf,hs,hb,df,dg,dl,hn,hd,h0,hr⟩ :=
    jet_reduction (by decide : 2 < 7) φ (by decide : 0 < 3) (by decide : 0 < 2)
      (by decide : 0 < 28) t.small.base t.large.base hc he (by rw [p.first]; decide) r ds
  rw [p.first,p.second] at dl
  have hm : Model (F.map φ) (G.map φ) (H.map φ) :=
    ⟨hb.map φ,divided φ hb,df.trans p.first.le,dg.trans p.second.le,by omega,hn,hd⟩
  obtain ⟨A,B,h⟩ := hm.quartics
  exact ⟨a,F,S,_,_,A,B,ha,hf,hs,h,h0,hr⟩

end J2.Seventeen
