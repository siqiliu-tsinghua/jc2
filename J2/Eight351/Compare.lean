module

public import J2.Eight351.Phase
public import J2.Eight351.Conic
public import J2.TripleClock.Reduce

/-! # All heavy sites give the same ratio of valuation exponents -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Reduction
open ClockReduction IsLocalRing
open TwoFiftyFive.Triple (num num_sub num_sdiff)
variable {ι : Type*} {s t r : Finset ι} {m : ι → ℕ}
open TripleClock (label)
open TwoFiftyFive.Triple (weightProduct product_map product_outer product_affine)
variable {K : Type*} [Field K] {i : ι}
variable {A : ValuationSubring K} {x y : ι → A} {a d u : A} {z : ResidueField A}
variable [CharP (ResidueField A) 19]

theorem label_value {k : K} (h : label k) : A.valuation k = 1 := by
  obtain ⟨l,⟨q,rfl,he⟩,hl⟩ := TripleClock.reduce_label h A
  exact (A.valuation_eq_one_iff q).mp ((residue_ne_zero_iff_isUnit q).mp
    (he.trans_ne (Cert.label_ne hl)))

theorem compare (h : Balanced s (A.subtype ∘ x) m)
    {b e : A} {v : ι → A} {w : ResidueField A}
    (g : Resolved t x y (sign m) u a d) (f : Resolved r x v (sign m) u b e)
    (ht : t = fibre s (red x) z) (hr : r = fibre s (red x) w)
    (ht' : 0 < num t m 8) (hr' : 0 < num r m 8) :
    size t m*(r.card-1) = size r m*(t.card-1) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp ht'
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hr'
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  obtain ⟨hj,hn⟩ := mem_fibre.mp hj
  obtain ⟨k,hk,h₁⟩ := h i (fibre_sub _ _ _ (ht ▸ hi)) hm
  obtain ⟨l,hl,h₂⟩ := h j (fibre_sub _ _ _ (hr ▸ hj)) hn
  have he := congrArg A.valuation (h₁.trans h₂.symm)
  rw [map_mul,map_mul,label_value hk,label_value hl,one_mul,one_mul,
    phase_value g ht hi hm,phase_value f hr hj hn] at he
  have hp : 0 < A.valuation d := A.valuation.pos_iff.mpr
    (fun hz => g.ne (Subtype.ext hz))
  have hf : A.valuation d < 1 := (A.valuation_lt_one_iff d).mp
    ((residue_eq_zero_iff d).mp g.small)
  apply (pow_right_strictAnti₀ hp hf).injective
  dsimp only
  rw [pow_mul,he,← pow_mul,Nat.mul_comm (size r m),pow_mul,← scale_value f,scale_value g,
    ← pow_mul,Nat.mul_comm]

omit [CharP (ResidueField A) 19] in
theorem descend (h : Balanced s (A.subtype ∘ x) m)
    (g : Resolved t x y (sign m) u a d) (ht : t = fibre s (red x) z)
    (ht' : 0 < num t m 8) : Balanced t (red y) m := by
  obtain ⟨c,h⟩ := h
  have hs : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  have fact (i : ι) (hi : i ∈ t) (hm : m i = 8) :
      ∃ k : A, label (residue A k) ∧
        A.subtype (d^size t m*(outer s t x m (x i)*(k*phase t y m i))) = c := by
    obtain ⟨l,hl,he⟩ := h i (hs hi) hm
    obtain ⟨q,⟨k,hk,hk'⟩,hq⟩ := TripleClock.reduce_label hl A
    refine ⟨k,hk' ▸ hq,?_⟩
    change A.subtype k = l at hk
    rw [← he,← hk,show phase s (A.subtype ∘ x) m i = A.subtype (phase s x m i) from
      (product_map ..).symm,← map_mul,phase_scale g hs hi hm]
    congr 1
    ring
  obtain ⟨i,hi⟩ := Finset.card_pos.mp ht'
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  obtain ⟨k,_,hk⟩ := fact i hi hm
  refine ⟨residue A k*phase t (red y) m i,fun j hj hn => ?_⟩
  obtain ⟨l,hl,he⟩ := fact j hj hn
  refine ⟨residue A l,hl,?_⟩
  have eq := congrArg (residue A) (mul_left_cancel₀ (pow_ne_zero _ g.ne)
    (Subtype.ext (he.trans hk.symm)))
  have hi' := (mem_fibre.mp (ht ▸ hi : i ∈ fibre s (red x) z)).2
  have hj' := (mem_fibre.mp (ht ▸ hj : j ∈ fibre s (red x) z)).2
  rw [map_mul,map_mul,map_mul,map_mul,outer_same hi',outer_same hj',phase,phase,
    product_map,product_map] at eq
  exact mul_left_cancel₀ (ht.symm ▸ outer_ne s x m z) eq

end Reduction

end J2.Eight351
