module

public import J2.Twenty345.Seven.Factors

/-! # The numerator of the first nonzero triple moment is genuinely linear -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Seven
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 7]

omit [CharP (ResidueField A) 7] in
theorem same_gap (h : Patch s x m u) {j : ι} (hi : i ∈ s) (hm : m i = 3)
    (hj : j ∈ s) (hn : m j = 3) : gap s (red x) i = gap s (red x) j := by
  have h₇ := left_ne_zero_of_mul ((associated h hi hm).ne_zero_iff.mpr h.ne)
  obtain ⟨V,⟨b,_,hb⟩,hv⟩ := h.clock
  have hi' := hv i hi
  have hj' := hv j hj
  norm_num [sign,hm,hn] at hi' hj'
  obtain ⟨v,hv⟩ := source h (Finset.card_pos.mpr ⟨i,mem_fibre.mpr ⟨hi,hm⟩⟩)
  rw [hv,mul_assoc,mul_right_inj' h₇] at hi' hj'
  rw [red,← gap_map,← gap_map,hi',hj',map_mul,map_mul,← eval_map_apply,← eval_map_apply,
    hb,eval_C,eval_C]

omit [CharP (ResidueField A) 7] in
theorem same_phase (l : Law s x m B) (hb : B.natDegree = 0)
    {j : ι} (hi : i ∈ s) (hm : m i = 3) (hj : j ∈ s) (hn : m j = 3) :
    phase s (red x) m i = phase s (red x) m j := by
  obtain ⟨H,c,⟨e,he,hH⟩,_,hv⟩ := l.values
  obtain ⟨b,hb',hB⟩ := l.constant_unit hb
  have hh := congrArg (residue A) ((hv i hi hm).trans (hv j hj hn).symm)
  simp only [map_mul,map_pow,phase,product_map,← eval_map_apply,hH,hB,eval_C] at hh
  exact mul_left_cancel₀ (pow_ne_zero 7 hb') (mul_right_cancel₀ he hh)

theorem nonconstant (h : Patch s x m u) (hs : Shape s m 5 0 5 6)
    (l : Law s x m B) (hb : B.natDegree = 0) : False := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hu := shallow h hs l hb
  obtain ⟨i,hi,j,hj,hn⟩ := Finset.one_lt_card.mp
    (show 1 < num s m 3 by rw [hs.triples];decide)
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  obtain ⟨hj,hj'⟩ := mem_fibre.mp hj
  obtain ⟨z,_,_,hz⟩ := power h (cluster hs)
  have hi' := phase_gap (small hs) hz hi hm
  have he := phase_gap (small hs) hz hj hj'
  rw [same_phase l hb hi hm hj hj',same_gap h hi hm hj hj'] at hi'
  have hv := unit_at h hu hj hj'
  rw [← residue_ne_zero_iff_isUnit,phase,product_map] at hv
  have hh := mul_left_cancel₀ hv (hi'.trans he.symm)
  have hx : red x i-z = red x j-z := frobenius_inj (ResidueField A) 7 hh
  exact hn (isolated h hu hi hm hj (sub_left_inj.mp hx))

end J2.Twenty345.Seven
