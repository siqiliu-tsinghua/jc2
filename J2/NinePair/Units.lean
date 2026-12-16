module

public import J2.NinePair.Reduction

/-! # Returning the two units to the original physical scale -/

@[expose] public section
noncomputable section
namespace J2.NinePair
open Polynomial GD Ninefold IsLocalRing

variable {K : Type*} [Field K] {P Q H R U V : Plane K} {a b z v u J t : K}
    {f g L A B T : K[X]} {m n i j d : ℕ}
open scoped Classical
variable [CharZero K]
variable {O : ValuationSubring K} {F G U₀ : O[X]}

private theorem quotient (h : Corner f g J) (hm : Model F G)
    (hf : F.map O.subtype = Good.dilate t f) (hg : G.map O.subtype = Good.dilate t g)
    (hu : Root U₀ F G)
    (hr : ∀ l, Agree 6 g (f*l) → v = u*l.coeff 5) :
    v*t^5 = u*O.subtype (U₀.coeff 5) := by
  obtain ⟨l,hl⟩ := Good.quotient_jet (by rw [coeff_zero_eq_eval_zero,h.left]) 6 g
  have he := (hu.quotient.lower (by decide : 6 ≤ 22)).map O.subtype
  rw [Polynomial.map_mul,hg,hf] at he
  have ht : Agree 6 (Good.dilate t (l*f)) (Good.dilate t g) := Good.agree_stretch hl t
  rw [map_mul] at ht
  have hh := he.trans ht.symm
  have hn : (Good.dilate t f).eval 0 ≠ 0 := by
    rw [← hf,← coeff_zero_eq_eval_zero,coeff_map,hm.left,map_one]; exact one_ne_zero
  rw [Agree,← sub_mul,mul_comm _ (Good.dilate t f),xpow_cancel hn] at hh
  have hc := Agree.coeff hh (by decide : 5 < 6)
  rw [coeff_map,Good.coeff_dilate] at hc
  rw [hr l (by rw [mul_comm]; exact hl.symm),hc,mul_assoc]

omit [CharZero K] in
private theorem scale (hu : u ≠ 0) (ht : t ≠ 0)
    {c e : K} (hv : v*t^5 = u*c) (he : 22*e = J/u^5*t^22) :
    v^22*22^5*u^3*e^5 = J^5*c^22 := by
  have hd : 22*e*u^5 = J*t^22 := by rw [he]; field_simp
  apply mul_right_cancel₀ (pow_ne_zero 22 hu)
  apply mul_right_cancel₀ (pow_ne_zero 110 ht)
  calc
    _ = (v*t^5)^22*(22*e*u^5)^5 := by ring
    _ = _ := by rw [hd,hv]; ring

variable [IsAlgClosed K]

/-- The two coefficients on the valuation ring are both units. Their
ratio of powers is independent of the scale used to obtain this model. -/
theorem Signal.units (h : Signal u J v) (hj : J ≠ 0)
    (O : ValuationSubring K) [CharP (ResidueField O) 11] :
    ∃ c e : O, residue O c = -1 ∧ (residue O e = 1 ∨ residue O e = -1) ∧
      v^22*22^5*u^3*(O.subtype e)^5 = J^5*(O.subtype c)^22 := by
  obtain ⟨hu,f,g,hw,hr⟩ := h.read hj
  obtain ⟨t,F,G,ht,hf,hg,hm,_,hs⟩ := hw.normalized O
  obtain ⟨V,hV⟩ := hm.root
  have hh : Model (F.map (residue O)) (G.map (residue O)) := by
    refine ⟨natDegree_map_le.trans hm.first,natDegree_map_le.trans hm.second,?_,?_,?_⟩
    · rw [coeff_map,hm.left,map_one]
    · rw [coeff_map,hm.right,map_one]
    simpa only [Polynomial.map_pow] using hm.agree.map (residue O)
  obtain ⟨hv,he⟩ := reduction hh (hV.map (residue O)) hs
  rw [coeff_map] at hv
  rw [← map_defect] at he
  refine ⟨V.coeff 5,defect F G,hv,he,scale hu ht (quotient hw hm hf hg hV hr) ?_⟩
  rw [map_defect,hf,hg,defect,← map_pow,← map_pow,← map_sub,Good.coeff_dilate,
    ← mul_assoc,← defect,defect_eq hw]

end J2.NinePair
