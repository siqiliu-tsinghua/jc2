module

public import J2.FivePairs.Mother
public import J2.FivePairs.Special
public import J2.SevenPairs.Reduction
public import J2.Good.Horner

/-! # The unique initial degree drop and integrality of the angular invariant -/

@[expose] public section
noncomputable section
namespace J2.FivePairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g l p q : K[X]} {F G L R : Polynomial (ResidueField A)} {a b c d t u v z r : K}
  {i j k m n : ℕ}

theorem Model.scale (h : Model f g r) (ha : a ≠ 0) : Model (Good.dilate a f) (Good.dilate a g) r := by
  obtain ⟨c,hc,he⟩ := h.source
  refine ⟨⟨by simp [coeff_dilate,h.f0],by simp [coeff_dilate,h.g0],
    (SevenPairs.deg_scale ha _).trans h.df,(SevenPairs.deg_scale ha _).trans h.dg,
    ⟨c*a^17,mul_ne_zero hc (pow_ne_zero _ ha),?_⟩⟩,?_,h.angle⟩
  · rw [← bracket_eq,bracket_dilate,bracket_eq,he,map_mul,map_pow,dilate_C,dilate_X,
      mul_pow,← mul_assoc,← map_pow,← map_mul]
  obtain ⟨E,v,hE,hv,hd,ht⟩ := h.cube
  refine ⟨Good.dilate a E,v,(dilate_degree ..).trans hE,hv,?_,?_⟩
  · simpa only [map_sub,map_mul,map_pow,dilate_C] using map_dvd (Good.dilate a) hd
  rw [coeff_dilate,coeff_dilate]
  linear_combination a^12*ht

theorem Model.reduce [CharZero K] [IsAlgClosed K] (h : Model f g r) (A : ValuationSubring K) [CharP (ResidueField A) 17] :
    ∃ p q F G L, Model p q r ∧ RedPoly A p F ∧ RedPoly A q G ∧ Special F G L := by
  obtain ⟨c,hc,he⟩ := h.source
  obtain ⟨l,hl,hd⟩ := Good.balance (by decide) (by decide) (by decide) h.f0 h.g0 hc he
  rw [h.df,h.dg] at hd
  have dl : l.natDegree ≤ 7 := by omega
  let o : Fin 3 → K[X] := ![f,g,l]
  have hb (i : Fin 3) : (o i).natDegree ≤ 12 := by
    fin_cases i
    · exact h.df.le.trans (by decide)
    · exact h.dg.le
    · exact dl.trans (by decide)
  have hb₀ (i : Fin 3) : (o i).coeff 0 = 1 := by
    fin_cases i
    · exact h.f0
    · exact h.g0
    · exact hl.l0
  obtain ⟨a,w,ha,hw,i,j,hj,hx⟩ := integral_family A o hb hb₀ ⟨0,h.df.trans_ne (by decide)⟩
  let φ := residue A
  have hr (i : Fin 3) : RedPoly A (Good.dilate a (o i)) ((w i).map φ) :=
    ⟨_,hw i,rfl⟩
  have hs : Balance 3 2 17 (w 0) (w 1) (w 2) := by
    apply Balance.of_map A.subtype A.subtype_injective
    rw [hw,hw,hw]
    exact hl.dilation a
  have hh := hs.map φ
  refine ⟨_,_,_,_,_,h.scale ha,hr 0,hr 1,hh,(hr 0).degree ((h.scale ha).df.le),
    (hr 1).degree ((h.scale ha).dg.le),(hr 2).degree ((dilate_degree _ _).trans dl),?_,?_⟩
  · by_contra! hu
    have ht : (w i).map φ = 1 := by
      fin_cases i
      · exact hu.1
      · exact hu.2.1
      · exact hu.2.2
    have := congrArg (fun u => coeff u j) ht
    simp [hx,coeff_one,hj] at this
  intro ht
  have hc' := hs.linear_contract φ (by decide : 17 = 2+(14+1)) 0 (by simpa [Good.linear] using ht)
  simpa [Good.linear] using hc'

theorem Quartic.reduce (h : Quartic r) (A : ValuationSubring K) [CharP (ResidueField A) 17] :
    ∃ t, Red A r t ∧ Quartic t := by
  let l : List ℤ := [64,-2832,47115,-23220,231660]
  have he : Check.Horner.val r l = 0 := by
    norm_num [Check.Horner.val,l]
    unfold Quartic at h
    linear_combination h
  have hu : Check.Horner.val (0:ResidueField A) l.reverse ≠ 0 := by
    norm_num [Check.Horner.val,l]
    change (231660:ResidueField A) ≠ 0
    intro hv
    have := (CharP.cast_eq_zero_iff (ResidueField A) 17 231660).mp (by simpa using hv)
    exact (by decide : ¬ 17 ∣ 231660) this
  obtain ⟨t,ht,hv⟩ := Check.Horner.reduce_root he hu
  refine ⟨_,ht,?_⟩
  norm_num [Check.Horner.val,l] at hv
  unfold Quartic
  linear_combination hv

end J2.FivePairs
