module

public import J2.ThreeEightyFour.AtlasRescale
import J2.Good.Family

/-! # Good reduction keeping the second variation nontrivial -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial TwoForty.Fifteen Good IsLocalRing

variable {K : Type*} [Field K] {A B T D E F G N P : K[X]} {J L u a c : K} {p q n : ℕ}

variable {O : ValuationSubring K} {A' D' P' T' F' : Polynomial (ResidueField O)}

private theorem div_red (h : RedPoly O P P') : RedPoly O P.divX P'.divX := by
  obtain ⟨p,rfl,rfl⟩ := h
  refine ⟨p.divX,?_,?_⟩ <;> ext i <;> rw [coeff_map,coeff_divX,coeff_divX,coeff_map]

private theorem var_red (ha : RedPoly O A A') (hp : RedPoly O P P') (j : ℕ) :
    RedPoly O (variation j A P) (variation j A' P') := by
  have h4 : RedPoly O 4 4 := by simpa using RedPoly.nat O 4
  exact (((h4.mul hp).mul ha.deriv).sub
    (((RedPoly.nat O j).mul ha).mul ((div_red hp).add hp.deriv)))

theorem Lower.red (h : Lower q A D P T F) (ha : RedPoly O A A') (hd : RedPoly O D D')
    (hp : RedPoly O P P') (ht : RedPoly O T T') (hf : RedPoly O F F')
    (hn : P' ≠ 0 ∨ T' ≠ 0 ∨ F' ≠ 0) : Lower q A' D' P' T' F' := by
  have hb := var_red ha hp 2
  have he := var_red hd hp 3
  have h2 : RedPoly O 2 2 := by simpa using RedPoly.nat O 2
  have h3 : RedPoly O 3 3 := by simpa using RedPoly.nat O 3
  have h4 : RedPoly O 4 4 := by simpa using RedPoly.nat O 4
  refine ⟨hp.degree h.dp,ht.degree h.dt,hf.degree h.df,(ht.coeff 0).of_eq_zero h.t₀,hn,
    (((h4.mul ha).mul ht).sub (hb.pow 2)).degree h.short,?_⟩
  have h₁ := (hb.mul he.deriv).sub ((h2.mul hb.deriv).mul he)
  have h₂ := (h₁.add ((h2.mul ha).mul hf.deriv)).sub (ha.deriv.mul hf)
  exact (h₂.sub ((h3.mul ht.deriv).mul hd)).degree h.equation

variable [IsAlgClosed K]

theorem Lower.weighted (h : Lower q A D P T F) (ha : RedPoly O A A') (hd : RedPoly O D D') :
    ∃ P' T' F', Lower q A' D' P' T' F' := by
  let φ : Fin 3 → K[X] := ![P,T,F]
  let weights : Fin 3 → ℕ := ![1,2,2]
  have hn : ∃ i, φ i ≠ 0 := by
    rcases h.nonzero with hp|ht|hf
    · exact ⟨0,hp⟩
    · exact ⟨1,ht⟩
    · exact ⟨2,hf⟩
  obtain ⟨v,M,hv,hm,j,hj⟩ := weighted_family O φ weights (by decide) hn
  have hp : RedPoly O (C v*P) (M 0) := by
    have hh := hm 0
    change RedPoly O (C (v^1)*P) (M 0) at hh
    rwa [pow_one] at hh
  refine ⟨M 0,M 1,M 2,(h.rescale hv).red ha hd hp (hm 1) (hm 2) ?_⟩
  fin_cases j
  · exact .inl hj
  · exact .inr (.inl hj)
  · exact .inr (.inr hj)

variable [CharZero K] [CharP (ResidueField O) p]

theorem lower_specialize (h : Spectrum A B T D E F G J u L a c)
    (hq : q = 6 ∨ q = 7) (ma : A.Monic) (md : D.Monic)
    (da : A.natDegree = 2*q) (dd : D.natDegree = 3*q) (db : B.natDegree ≤ q+8)
    (dt : T.natDegree = 16) (df : F.natDegree ≤ q+16) (hd : (delta A B T).natDegree ≤ 14)
    (hp : 6*q < p) :
    ∃ (U V P T F : Polynomial (ResidueField O)), Apex q U V ∧ Lower q U V P T F := by
  obtain ⟨s,U,V,hs,hu,hv,he⟩ :=
    specialize_angle h.angle ma md da dd (by omega) O hp
  obtain ⟨P',T',F',hx⟩ := lower_zoom h hq da db dt df hd hs
    (inv_ne_zero (pow_ne_zero (2*q) hs)) (inv_ne_zero (pow_ne_zero (3*q) hs))
    (normalize_monic hs ma da)
  obtain ⟨P'',T'',F'',hx'⟩ := hx.weighted hu hv
  exact ⟨U,V,P'',T'',F'',he,hx'⟩

theorem System.reduce (h : System q A B T D E F G a c L u J) (hq : q = 6 ∨ q = 7)
    (hp : 6*q < p) :
    ∃ (U V P T F : Polynomial (ResidueField O)), Apex q U V ∧ Lower q U V P T F := by
  have ht := h.spectrum
  have ha := zoom_monic one_ne_zero ht.angle.na h.da
  have hd := zoom_monic one_ne_zero ht.angle.nb h.dd
  have hb := inv_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr ht.angle.na)
    (pow_ne_zero (2*q) one_ne_zero))
  have hv := inv_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr ht.angle.nb)
    (pow_ne_zero (3*q) one_ne_zero))
  have hs : (delta A B T).natDegree ≤ 14 := by
    have hh := h.short
    rcases hq with rfl|rfl <;> exact hh
  exact lower_specialize (ht.zoomed one_ne_zero hb hv) hq ha hd
    (zoom_exact one_ne_zero hb h.da) (zoom_exact one_ne_zero hv h.dd)
    ((zoom_degree ..).trans h.db) (zoom_exact one_ne_zero hb h.dc)
    ((zoom_degree ..).trans h.df) ((zoom_delta ..).trans hs) hp

end J2.ThreeEightyFour.Atlas
