module

public import J2.Seventeen.Model
public import J2.Seventeen.Bounds
public import J2.Good.Newton

/-! # Integral normalization of the two powers and the short square root -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Good GD

variable {K E : Type*} [Field K] [Field E] {f g l s P Q : K[X]} {u L a : K}
    {R : ValuationSubring K} {F G H S : Polynomial R}

theorem map_difference [CharZero K] (φ : R →+* E)
    (h : Balance 3 2 28 f g l) (hc : ∃ c, theta 3 2 f g = C c*X^28)
    (hf : F.map R.subtype = dilate a f) (hg : G.map R.subtype = dilate a g)
    (hh : H.map R.subtype = dilate a l) :
    ∃ c, (F.map φ)^3-(G.map φ)^2 = H.map φ*(C c*X^28) := by
  obtain ⟨c,hc⟩ := hc
  have hd : f^3-g^2 = l*(C (c/28)*X^28) := by
    have ht := h.first
    rw [bracket_eq,hc] at ht
    apply mul_left_cancel₀ (show (↑(28:ℕ):K[X]) ≠ 0 by exact Nat.cast_ne_zero.mpr (by decide))
    rw [ht,← C_eq_natCast,← mul_assoc,mul_comm _ l,← mul_assoc]
    have hc' : C (↑(28:ℕ):K)*C (c/28) = C c := by
      rw [← map_mul]
      apply congrArg C
      norm_num
      field_simp
    linear_combination -l*X^28*hc'
  let W := F^3-G^2
  have hw : W.map R.subtype = H.map R.subtype*(C (c/28*a^28)*X^28) := by
    unfold W
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_pow,hf,hg,hh,
      ← map_pow,← map_pow,← map_sub,hd,map_mul,map_mul,dilate_C,map_pow,dilate_X,
      mul_pow,map_mul,map_pow]
    ring
  have he : W = H*(C (W.coeff 28)*X^28) := by
    apply Polynomial.map_injective R.subtype R.subtype_injective
    rw [Polynomial.map_mul,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,← coeff_map,hw]
    have hz : (H.map R.subtype).coeff 0 = 1 := by rw [hh,coeff_dilate,h.l0,pow_zero,one_mul]
    rw [← mul_assoc,show 28 = 0+28 by rfl,coeff_mul_X_pow,coeff_mul_C,hz,one_mul,mul_assoc]
  refine ⟨φ (W.coeff 28),?_⟩
  simpa only [W,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,map_C,map_X] using
    congrArg (Polynomial.map φ) he

variable {n : ℕ}

theorem map_square (φ : R →+* E) (h : Jet 1 2 (n+1) f s)
    (hf : F.map R.subtype = dilate a f) (hs : S.map R.subtype = dilate a s) :
    (S.map φ).coeff 0 = 1 ∧ Agree (n+1) ((S.map φ)^2) (F.map φ) := by
  have hi : S.coeff 0 = 1 := by
    apply R.subtype_injective
    rw [← coeff_map,hs,coeff_dilate,pow_zero,mul_one,coeff_zero_eq_eval_zero,h.value,map_one]
  refine ⟨by rw [coeff_map,hi,map_one],?_⟩
  rw [← Polynomial.map_pow]
  apply Agree.map
  apply Agree.of_map R.subtype R.subtype_injective
  rw [Polynomial.map_pow,hs,hf]
  simpa only [Agree,pow_one] using (jet_dilate h a).agree

theorem one_of_square [CharP E 7] {T : E[X]} (ht : T.coeff 0 = 1) (hd : T.natDegree ≤ n)
    (he : Agree (n+1) (T^2) 1) : T = 1 := by
  rw [Agree,show T^2-1 = (T+1)*(T-1) by ring] at he
  apply eq_of_low_congr hd (by simp)
  refine (xpow_cancel (f := T+1) ?_).mp he
  rw [eval_add,eval_one,← coeff_zero_eq_eval_zero,ht,one_add_one_eq_two]
  exact natCast_nonzero (by decide : 0 < 2) (by decide : 2 < 7)

theorem reduce [CharZero K] [IsAlgClosed K] [CharP E 7] [IsAlgClosed E]
    (φ : R →+* E) (t : Terminal 2 3 17 3 28 P Q f g u L)
    (r : Jet 1 2 (n+1) f s) (ds : s.natDegree ≤ n) (hn : n ≤ 17) :
    ∃ (a : K) (F S : Polynomial R) (G H A B : E[X]), a ≠ 0 ∧
      F.map R.subtype = dilate a f ∧ S.map R.subtype = dilate a s ∧
      Quartics (F.map φ) G H A B ∧ (S.map φ).coeff 0 = 1 ∧
      Agree (n+1) ((S.map φ)^2) (F.map φ) := by
  obtain ⟨c,hc,he⟩ := t.bracket
  have p := pair t
  obtain ⟨l,hl,dl⟩ := balance (by decide : 0 < 3) (by decide : 0 < 2)
    (by decide : 0 < 28) t.small.base t.large.base hc he
  rw [p.first,p.second] at dl
  have dl' : l.natDegree ≤ 6 := by omega
  let v : Fin 4 → K[X] := ![f,g,l,s]
  have hv (i : Fin 4) : (v i).natDegree ≤ 17 := by
    fin_cases i
    · exact p.first.le.trans (by decide)
    · exact p.second.le
    · exact dl'.trans (by decide)
    · exact ds.trans hn
  have h0 (i : Fin 4) : (v i).coeff 0 = 1 := by
    fin_cases i
    · exact hl.f0
    · exact hl.g0
    · exact hl.l0
    · exact (coeff_zero_eq_eval_zero s).trans r.value
  obtain ⟨a,w,ha,hw,i,k,hk,hx⟩ := integral_family R v hv h0
    ⟨0,show f.natDegree ≠ 0 by rw [p.first]; decide⟩
  have hb : Balance 3 2 28 (w 0) (w 1) (w 2) := by
    apply Balance.of_map R.subtype R.subtype_injective
    rw [hw,hw,hw]
    exact hl.dilation a
  obtain ⟨hs,hr⟩ := map_square φ r (hw 0) (hw 3)
  have hm : Model ((w 0).map φ) ((w 1).map φ) ((w 2).map φ) := by
    refine ⟨hb.map φ,divided φ hb,(degree_reduce φ (hw 0)).trans p.first.le,
      (degree_reduce φ (hw 1)).trans p.second.le,(degree_reduce φ (hw 2)).trans dl',?_,
      map_difference φ hl ⟨_,he⟩ (hw 0) (hw 1) (hw 2)⟩
    rintro ⟨hf,hg,hh⟩
    have hw' : (w i).map φ = 1 := by
      fin_cases i
      · exact hf
      · exact hg
      · exact hh
      · rw [hf] at hr
        exact one_of_square hs ((degree_reduce φ (hw 3)).trans ds) hr
    have hh' := congrArg (fun y : E[X] => y.coeff k) hw'
    simp [hx,coeff_one,hk] at hh'
  obtain ⟨A,B,h⟩ := hm.quartics
  exact ⟨a,w 0,w 3,_,_,A,B,ha,hw 0,hw 3,h,hs,hr⟩

end J2.Seventeen
