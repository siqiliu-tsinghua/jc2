module

public import J2.TwentyThree.Partner
public import J2.TwentyThree.Integral

/-! # The three moment conditions of the compressed twenty-threefold angle -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q f g s : K[X]} {u L : K}

theorem ninth (t : Terminal 2 3 23 3 38 P Q f g u L) (r : Jet 1 2 11 f s) :
    s.coeff 9 ≠ 0 := by
  intro hz
  obtain ⟨df,dg⟩ := degrees t
  obtain ⟨S,hs,ds⟩ := jet_truncate 1 (by decide : 0 < 2) (by decide : 0 < 10) r.base
  have h := hs.unique (r.lower (by decide))
  have hd : S.natDegree ≤ 8 := by
    by_contra he
    have hn : S ≠ 0 := by intro e; simpa [e] using hs.value
    apply leadingCoeff_ne_zero.mpr hn
    rw [← coeff_natDegree,show S.natDegree = 9 by omega,h _ (by decide),hz]
  have hn : S.coeff 8 ≠ 0 := by rw [h _ (by decide)]; exact (both t r).1
  obtain ⟨M,U,Z,ht⟩ := Jet.cubic_top (m := 6) (u := 4) (z := 2)
    t.jet hs hd (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,_,_,_,ha⟩ := shorten ht hn
  exact ha.absurd

structure Angle (f s : K[X]) : Prop where
  jet : Jet 1 2 11 f s
  eighth : s.coeff 8 ≠ 0
  ninth : s.coeff 9 ≠ 0
  paired : 5*s.coeff 8*s.coeff 10 ≠ 6*s.coeff 9^2

theorem angle (t : Terminal 2 3 23 3 38 P Q f g u L) :
    ∃ s, Angle f s := by
  obtain ⟨s,hs,_⟩ := jet_truncate 1 (by decide : 0 < 2) (by decide : 0 < 11) t.jet.base
  obtain ⟨ha,hb⟩ := both t hs
  exact ⟨s,hs,ha,ninth t hs,hb⟩

end J2.TwentyThree
