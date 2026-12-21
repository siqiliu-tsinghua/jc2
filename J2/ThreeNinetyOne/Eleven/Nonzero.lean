module

public import J2.ThreeNinetyOne.Eleven.Plus
public import J2.GD.Terminal
import J2.Good.IntegralJet
import J2.Good.JetReduction
import J2.Good.Closed
import J2.Good.Valuation

/-! # The sixth and seventh coefficients at the elevenfold point -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {E : Type*} [Field E] [CharP E 7] {A B f g s : K[X]} {a J : K}

theorem reduce_rows {O : ValuationSubring K} (φ : O →+* E)
    (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1)
    (df : f.natDegree ≤ 22) (dg : g.natDegree ≤ 27)
    {j : K} (hj : j ≠ 0) (he : GD.theta 5 4 f g = C j*X^49) :
    ∃ (d : K) (F G : Polynomial O) (l : E[X]),
      d ≠ 0 ∧ F.map O.subtype = dilate d f ∧ G.map O.subtype = dilate d g ∧
      F.coeff 0 = 1 ∧ Model (F.map φ) (G.map φ) l := by
  obtain ⟨l,hu,hd⟩ := balance (by decide) (by decide) (by decide)
    hf hg hj he
  have hs := theta_le 5 4 f g
  rw [he,natDegree_C_mul hj,natDegree_X_pow] at hs
  have dl : l.natDegree ≤ 61 := by omega
  let b : Fin 3 → K[X] := ![f,g,l]
  have hb (i : Fin 3) : (b i).natDegree ≤ 61 := by
    fin_cases i
    · exact df.trans (by decide)
    · exact dg.trans (by decide)
    · exact dl
  have hb₀ (i : Fin 3) : (b i).coeff 0 = 1 := by
    fin_cases i
    · exact hf
    · exact hg
    · exact hu.l0
  obtain ⟨d,F,hd',hF,i,k,hk,hx⟩ := integral_family O b hb hb₀
    ⟨0,show f.natDegree ≠ 0 by omega⟩
  have ht : Balance 5 4 49 (F 0) (F 1) (F 2) := by
    apply Balance.of_map O.subtype O.subtype_injective
    rw [hF,hF,hF]
    exact hu.dilation d
  have hv := ht.map φ
  refine ⟨d,F 0,F 1,(F 2).map φ,hd',hF 0,hF 1,ht.f0,hv.f0,hv.g0,hv.l0,
    (degree_reduce φ (hF 0)).trans df,(degree_reduce φ (hF 1)).trans dg,
    (degree_reduce φ (hF 2)).trans dl,?_,
    map_difference (by decide) φ hu ⟨j,he⟩ (hF 0) (hF 1) (hF 2),relation φ ht⟩
  by_contra! h
  have hh : (F i).map φ = 1 := by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hh' := congrArg (fun u => coeff u k) hh
  simp [hx,coeff_one,hk] at hh'

theorem reduce {O : ValuationSubring K} (φ : O →+* E)
    (t : Terminal 4 5 11 2 49 A B f g a J) :
    ∃ (d : K) (F G : Polynomial O) (l : E[X]),
      F.map O.subtype = dilate d f ∧ G.map O.subtype = dilate d g ∧
      F.coeff 0 = 1 ∧ Model (F.map φ) (G.map φ) l := by
  obtain ⟨j,hj,he⟩ := t.bracket
  obtain ⟨d,F,G,l,_,hF,hG,h₀,h⟩ := reduce_rows φ t.small.base t.large.base
    (by have := t.small.low; omega) (by have := t.large.low; omega) hj he
  exact ⟨d,F,G,l,hF,hG,h₀,h⟩

omit [IsAlgClosed K] [CharZero K] [CharP E 7] in
theorem missing_map {O : ValuationSubring K} (φ : O →+* E) {U : Polynomial O} {d : K}
    (hu : Agree 8 (U.map O.subtype) (dilate d s)) (hm : Missing s) : Missing (U.map φ) := by
  have hh (i : ℕ) (hi : i < 8) (he : s.coeff i = 0) : (U.map φ).coeff i = 0 := by
    have hz : U.coeff i = 0 := by
      apply O.subtype_injective
      rw [← coeff_map,hu.coeff hi,coeff_dilate,he,zero_mul,map_zero]
    rw [coeff_map,hz,map_zero]
  exact ⟨hh 6 (by decide) hm.1,hh 7 (by decide) hm.2⟩

theorem nonzero (t : Terminal 4 5 11 2 49 A B f g a J) (r : Jet 1 4 8 f s) :
    s.coeff 6 ≠ 0 ∨ s.coeff 7 ≠ 0 := by
  by_contra! hm
  obtain ⟨O,hp⟩ := over_prime K (by decide : Nat.Prime 7)
  let := closed_residue O
  let φ := IsLocalRing.residue O
  obtain ⟨d,F,G,l,hF,hG,h₀,h⟩ := reduce φ t
  have hu : Agree 8 (dilate d s * F.map O.subtype) (G.map O.subtype) := by
    rw [hF,hG,mul_comm]
    have hh := (jet_dilate (t.jet.lower (by decide : 8 ≤ 49)) d).quotient
      (p := 1) (j := 1) (jet_dilate r d) rfl
    simpa only [pow_one] using hh.symm
  obtain ⟨U,hU⟩ := integral_jet O.subtype h₀ hu
  have hv : (U.map φ).coeff 0 = 1 := by
    have hi : U.coeff 0 = 1 := by
      apply O.subtype_injective
      rw [← coeff_map,hU.coeff (by decide : 0 < 8),coeff_dilate,pow_zero,mul_one,
        coeff_zero_eq_eval_zero,r.value,map_one]
    rw [coeff_map,hi,map_one]
  have hr : Agree 8 ((U.map φ)^4) (F.map φ) := by
    rw [← Polynomial.map_pow]
    apply Agree.map
    apply Agree.of_map O.subtype O.subtype_injective
    rw [Polynomial.map_pow,hF]
    apply (hU.pow 4).trans
    simpa only [Agree,pow_one] using (jet_dilate r d).agree
  apply h.detect
  apply (missing_map φ hU hm).replace
  apply Agree.trans _ (hr.pow 37)
  rw [show ((U.map φ)^4)^37 = U.map φ*((U.map φ)^49)^3 by ring]
  simpa only [one_pow,mul_one] using (Agree.refl (U.map φ)).mul ((high hv).pow 3) |>.symm

end J2.ThreeNinetyOne.Eleven
