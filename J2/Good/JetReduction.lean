module

public import J2.Good.Newton
public import J2.Good.Specialize
public import J2.Good.Balance
public import J2.GD.Jet.Linear
public import J2.GD.Jet.Agree

/-! # Simultaneous reduction of a balanced pair and its short square root -/

@[expose] public section
noncomputable section
namespace J2.Good
open Polynomial GD

variable {K E : Type*} [Field K] [Field E] {f g l s : K[X]} {a : K} {m d q p : ℕ}
    {R : ValuationSubring K} {F G H S : Polynomial R}

theorem map_difference [CharZero K] (hq : 0 < q) (φ : R →+* E)
    (h : Balance m d q f g l) (hc : ∃ c, theta m d f g = C c*X^q)
    (hf : F.map R.subtype = dilate a f) (hg : G.map R.subtype = dilate a g)
    (hh : H.map R.subtype = dilate a l) :
    ∃ c, (F.map φ)^m-(G.map φ)^d = H.map φ*(C c*X^q) := by
  obtain ⟨c,hc⟩ := hc
  have hd : f^m-g^d = l*(C (c/q)*X^q) := by
    have ht := h.first
    rw [bracket_eq,hc] at ht
    apply mul_left_cancel₀ (show (↑q:K[X]) ≠ 0 by exact Nat.cast_ne_zero.mpr hq.ne')
    rw [ht,← C_eq_natCast,← mul_assoc,mul_comm _ l,← mul_assoc]
    have hc' : C (↑q:K)*C (c/q) = C c := by
      rw [← map_mul]
      apply congrArg C
      have hn : (q:K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      field_simp
    linear_combination -l*X^q*hc'
  let W := F^m-G^d
  have hw : W.map R.subtype = H.map R.subtype*(C (c/q*a^q)*X^q) := by
    unfold W
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_pow,hf,hg,hh,
      ← map_pow,← map_pow,← map_sub,hd,map_mul,map_mul,dilate_C,map_pow,dilate_X,
      mul_pow,map_mul,map_pow]
    ring
  have he : W = H*(C (W.coeff q)*X^q) := by
    apply Polynomial.map_injective R.subtype R.subtype_injective
    rw [Polynomial.map_mul,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,← coeff_map,hw]
    have hz : (H.map R.subtype).coeff 0 = 1 := by rw [hh,coeff_dilate,h.l0,pow_zero,one_mul]
    have hx (Y : K[X]) : (Y*X^q).coeff q = Y.coeff 0 := by
      simpa using coeff_mul_X_pow Y q 0
    rw [← mul_assoc,hx,coeff_mul_C,hz,one_mul,mul_assoc]
  refine ⟨φ (W.coeff q),?_⟩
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

theorem one_of_square [CharP E p] (hp : 2 < p) {T : E[X]} (ht : T.coeff 0 = 1) (hd : T.natDegree ≤ n)
    (he : Agree (n+1) (T^2) 1) : T = 1 := by
  rw [Agree,show T^2-1 = (T+1)*(T-1) by ring] at he
  apply eq_of_low_congr hd (by simp)
  refine (xpow_cancel (f := T+1) ?_).mp he
  rw [eval_add,eval_one,← coeff_zero_eq_eval_zero,ht,one_add_one_eq_two]
  exact natCast_nonzero (by decide : 0 < 2) hp

/-- Normalize all three balanced polynomials and a truncated square root at once.
Keeping the integral witnesses lets us divide selected rows before reduction. -/
theorem jet_reduction [CharZero K] [IsAlgClosed K] [CharP E p] (hp : 2 < p)
    (φ : R →+* E) (hm : 0 < m) (hd : 0 < d) (hq : 0 < q)
    (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) {c : K} (hc : c ≠ 0)
    (he : theta m d f g = C c*X^q) (hdf : f.natDegree ≠ 0)
    (r : Jet 1 2 (n+1) f s) (ds : s.natDegree ≤ n) :
    ∃ (a : K) (F G H S : Polynomial R), a ≠ 0 ∧
      F.map R.subtype = dilate a f ∧ S.map R.subtype = dilate a s ∧
      Balance m d q F G H ∧ (F.map φ).natDegree ≤ f.natDegree ∧
      (G.map φ).natDegree ≤ g.natDegree ∧
      q+(H.map φ).natDegree ≤ max (m*f.natDegree) (d*g.natDegree) ∧
      ¬ (F.map φ = 1 ∧ G.map φ = 1 ∧ H.map φ = 1) ∧
      (∃ b, (F.map φ)^m-(G.map φ)^d = H.map φ*(C b*X^q)) ∧
      (S.map φ).coeff 0 = 1 ∧ Agree (n+1) ((S.map φ)^2) (F.map φ) := by
  obtain ⟨l,hl,dl⟩ := balance hm hd hq hf hg hc he
  let v : Fin 4 → K[X] := ![f,g,l,s]
  have hv (i : Fin 4) : (v i).natDegree ≤
      max (max f.natDegree g.natDegree) (max l.natDegree s.natDegree) := by
    fin_cases i
    · exact (le_max_left ..).trans (le_max_left ..)
    · exact (le_max_right ..).trans (le_max_left ..)
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
  have h0 (i : Fin 4) : (v i).coeff 0 = 1 := by
    fin_cases i
    · exact hl.f0
    · exact hl.g0
    · exact hl.l0
    · exact (coeff_zero_eq_eval_zero s).trans r.value
  obtain ⟨a,w,ha,hw,i,k,hk,hx⟩ := integral_family R v hv h0
    ⟨0,hdf⟩
  have hb : Balance m d q (w 0) (w 1) (w 2) := by
    apply Balance.of_map R.subtype R.subtype_injective
    rw [hw,hw,hw]
    exact hl.dilation a
  obtain ⟨hs,hr⟩ := map_square φ r (hw 0) (hw 3)
  refine ⟨a,w 0,w 1,w 2,w 3,ha,hw 0,hw 3,hb,degree_reduce φ (hw 0),
    degree_reduce φ (hw 1),(Nat.add_le_add_left (degree_reduce φ (hw 2)) q).trans dl,?_,
    map_difference hq φ hl ⟨_,he⟩ (hw 0) (hw 1) (hw 2),hs,hr⟩
  rintro ⟨hf,hg,hh⟩
  have hw' : (w i).map φ = 1 := by
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
    · rw [hf] at hr
      exact one_of_square hp hs ((degree_reduce φ (hw 3)).trans ds) hr
  have hh' := congrArg (fun y : E[X] => y.coeff k) hw'
  simp [hx,coeff_one,hk] at hh'

end J2.Good
