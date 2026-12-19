module

public import J2.Octuple380.Reduction
public import J2.Good.Multiple
public import J2.Good.JetReduction
public import J2.Good.Closed

/-! # Specialization at seven, including the normalized power difference -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open IsLocalRing Good GD
local notation "δ" => GD.radial

scoped instance seven : Fact (Nat.Prime 7) := ⟨by decide⟩

section
variable [CharP K 7]
local notation "Φ" => frobenius K 7

structure Special (f g L : K[X]) (c : K) : Prop where
  balance : Balance 5 3 21 f g L
  df : f.natDegree ≤ 8
  dg : g.natDegree ≤ 13
  dl : L.natDegree ≤ 19
  active : ¬(f = 1 ∧ g = 1 ∧ L = 1)
  diff : f^5-g^3 = L*(C c*X^21)
  equation :
    let W := contract 7 (L*g^4)
    let T := g.map Φ
    (3*W+δ W)*T-δ T*W = 3*contract 7 (f^4*g^3)*T
  compatible : ∃ U H, Compatible f U H

theorem Compatible.constant (h : Compatible (1:K[X]) U H) : U = 1 := by
  have hz : H.coeff 19 = 0 := by
    simpa [GD.radial] using h.logarithm.coeff (by decide : 19 < 41)
  have hu : U.coeff 19 = 0 := (mul_eq_zero.mp (h.mark.trans hz)).resolve_left
    (by intro h9; rw [← Nat.cast_ofNat,CharP.cast_eq_zero_iff _ 7] at h9; contradiction)
  obtain ⟨T,ht,he⟩ := power_diff h.jet.value (eval_one (x := (0:K))) 3
  have hd := h.jet.agree
  rw [one_pow] at he
  rw [one_pow,he,xpow_cancel (by
    intro he'; rw [ht,CharP.cast_eq_zero_iff _ 7] at he'; contradiction)] at hd
  ext i
  rcases lt_trichotomy i 19 with hi|hi|hi
  · exact Agree.coeff (show Agree 19 U 1 from hd) hi
  · subst i; simp [hu,coeff_one]
  rw [coeff_eq_zero_of_natDegree_lt (h.du.trans_lt hi),coeff_one,ite_eq_right (by omega)]

theorem Special.flat (h : Special f g L c) : GD.theta 5 3 f g = 0 := by
  have he := h.balance.first
  rw [show (↑(21:ℕ) : K[X]) = 0 by rw [CharP.cast_eq_zero_iff _ 7]; decide,zero_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (ne_zero h.balance.l0)

end

set_option maxHeartbeats 700000 in
theorem to_seven [CharZero K] [IsAlgClosed K] (O : ValuationSubring K)
    [CharP (ResidueField O) 7] (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1)
    (df : f.natDegree ≤ 8) (dg : g.natDegree ≤ 13) (hk : k ≠ 0)
    (he : GD.theta 5 3 f g = C k*X^21) (h : Compatible f U H) :
    ∃ (F G T : Polynomial (ResidueField O)) (c : ResidueField O), Special F G T c := by
  obtain ⟨L,hl,dl⟩ := balance (by decide : 0 < 5) (by decide : 0 < 3)
    (by decide : 0 < 21) hf hg hk he
  have hd := theta_le 5 3 f g
  rw [he,natDegree_C_mul hk,natDegree_X_pow] at hd
  let v : Fin 4 → K[X] := ![f,g,L,U]
  have hv (i : Fin 4) : (v i).natDegree ≤ 19 := by
    fin_cases i
    · exact df.trans (by decide)
    · exact dg.trans (by decide)
    · change L.natDegree ≤ 19
      omega
    exact h.du
  have h0 (i : Fin 4) : (v i).coeff 0 = 1 := by
    fin_cases i
    · exact hf
    · exact hg
    · exact hl.l0
    exact (coeff_zero_eq_eval_zero U).trans h.jet.value
  obtain ⟨a,w,_,hw,i,j,hj,hx⟩ := integral_family O v hv h0
    ⟨0,by change f.natDegree ≠ 0; omega⟩
  have hb : Balance 5 3 21 (w 0) (w 1) (w 2) := by
    apply Balance.of_map O.subtype O.subtype_injective
    rw [hw,hw,hw]
    exact hl.dilation a
  let φ := residue O
  obtain ⟨c,hc⟩ := map_difference (by decide : 0 < 21) φ hl ⟨_,he⟩ (hw 0) (hw 1) (hw 2)
  obtain ⟨Y,hy⟩ := (h.stretch a).reduce
    (show RedPoly O _ ((w 0).map φ) from ⟨w 0,hw 0,rfl⟩)
    (show RedPoly O _ ((w 3).map φ) from ⟨w 3,hw 3,rfl⟩)
  refine ⟨_,_,_,c,hb.map φ,(degree_reduce φ (hw 0)).trans df,(degree_reduce φ (hw 1)).trans dg,
    (degree_reduce φ (hw 2)).trans (hv 2),?_,hc,?_,⟨_,Y,hy⟩⟩
  · rintro ⟨hf,hg,hh⟩
    have hw' : (w i).map φ = 1 := by
      fin_cases i
      · exact hf
      · exact hg
      · exact hh
      rw [hf] at hy
      exact hy.constant
    have he' := congrArg (fun P : Polynomial (ResidueField O) => P.coeff j) hw'
    simp [hx,coeff_one,hj] at he'
  have ht := Balance.contract_multiple (p := 7) (k := 3) (v := 3) φ hb (by decide)
  simpa only [Nat.cast_ofNat,GD.radial] using ht

end J2.Octuple380
