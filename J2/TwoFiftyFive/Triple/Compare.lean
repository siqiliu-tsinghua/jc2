module

public import J2.TwoFiftyFive.Triple.Fibre

/-! # Comparing the seventh powers on fibres of sizes five and seven -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial IsLocalRing ClockReduction

open scoped Classical

variable {K ι : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {a d u : A} {α β c : K} {i : ι}

theorem phase_value (g : Resolved t x y (sign m) u a d) {z : ResidueField A}
    (ht : t = fibre s (red x) z) (hi : i ∈ t) (hm : m i = 3) :
    A.valuation (phase s (A.subtype ∘ x) m i) = A.valuation d ^ size t m := by
  obtain ⟨v,hv,he⟩ := phase_factor g ht hi hm
  unfold phase at he ⊢
  rw [← product_map,he,map_mul,map_pow,map_mul,map_pow,
    (show A.valuation (A.subtype v) = 1 from (A.valuation_eq_one_iff v).mp hv),mul_one]
  rfl

theorem scale_value (g : Resolved t x y (sign m) u a d) :
    A.valuation u = A.valuation d ^ (t.card-1) := by
  obtain ⟨v,hv,he⟩ := g.size
  change A.valuation (A.subtype u) = _
  rw [he,map_mul,map_pow,map_mul,map_pow,
    (show A.valuation (A.subtype v) = 1 from (A.valuation_eq_one_iff _).mp hv),mul_one]
  rfl

theorem local_gap (g : Resolved t x y (sign m) u a d)
    {j : ι} (hi : i ∈ t) (hj : j ∈ t) (hn : i ≠ j) :
    A.valuation (A.subtype (x i-x j)) = A.valuation d := by
  have hv : IsUnit (y i-y j) := by
    rw [← residue_ne_zero_iff_isUnit,map_sub,sub_ne_zero]
    exact fun e => hn (g.distinct hi hj e)
  rw [g.scale i hi,g.scale j hj,add_sub_add_left_eq_sub,← mul_sub,map_mul,map_mul,
    (show A.valuation (A.subtype (y i-y j)) = 1 from (A.valuation_eq_one_iff _).mp hv),mul_one]
  rfl

theorem comparison {Γ : Type*} [LinearOrderedCommMonoidWithZero Γ]
    {D E v w : Γ} {l : ℕ} (hp : 0 < E) (he : E < 1)
    (hd : D^6 = E^4) (hl : 7 ≤ l) (hw : 0 < w)
    (hh : v^7*D^2 = w^7*E^l) : v < w*D := by
  have he' : E^l < D^9 := by
    apply lt_of_pow_lt_pow_left₀ 2 zero_le
    rw [← pow_mul,← pow_mul,show 9*2 = 6*3 from rfl,pow_mul D 6,hd,← pow_mul]
    apply (pow_le_pow_of_le_one zero_le he.le (show 13 ≤ l*2 by omega)).trans_lt
    rw [show 13 = 4*3+1 from rfl,pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hp _) he
  apply lt_of_pow_lt_pow_left₀ 7 zero_le
  refine lt_of_mul_lt_mul_right ?_ (show 0 ≤ D^2 from zero_le)
  rw [hh,mul_pow,mul_assoc,← pow_add]
  exact mul_lt_mul_of_pos_left he' (pow_pos hw _)

theorem affine_bound (x y z : A) (α β : K)
    (hi : A.valuation (α+β*A.subtype x) <
      A.valuation (α+β*A.subtype z)*A.valuation (A.subtype (x-y)))
    (hj : A.valuation (α+β*A.subtype y) <
      A.valuation (α+β*A.subtype z)*A.valuation (A.subtype (x-y))) : False := by
  have he : (α+β*A.subtype z)*A.subtype (x-y) =
      (α+β*A.subtype x)*A.subtype (z-y)+(α+β*A.subtype y)*A.subtype (x-z) := by
    simp only [map_sub]
    ring
  have h₀ := A.valuation.map_add ((α+β*A.subtype x)*A.subtype (z-y))
    ((α+β*A.subtype y)*A.subtype (x-z))
  rw [← he,map_mul,map_mul,map_mul] at h₀
  have hu (l : A) : A.valuation (A.subtype l) ≤ 1 := (A.valuation_le_one_iff _).mpr l.prop
  exact (max_lt ((mul_le_of_le_one_right zero_le (hu (z-y))).trans_lt hi)
    ((mul_le_of_le_one_right zero_le (hu (x-z))).trans_lt hj)).not_ge h₀

theorem Powers.five_seven {b f : A} {r : Finset ι} {v : ι → A} {z z' : ResidueField A}
    (h : Powers s (A.subtype ∘ x) m α β c)
    (g : Resolved t x y (sign m) u a d) (g' : Resolved r x v (sign m) u b f)
    (ht : t = fibre s (red x) z) (hr : r = fibre s (red x) z')
    (ht' : t.card = 7) (hr' : r.card = 5) (he : size t m = 2) (hl : 7 ≤ size r m)
    (hn : 2 ≤ num t m 3) (hm : 1 ≤ num r m 3) : False := by
  have hh := (scale_value g).symm.trans (scale_value g')
  rw [ht',hr'] at hh
  have hp : 0 < A.valuation f := A.valuation.pos_iff.mpr
    (fun hz => g'.ne (Subtype.ext hz))
  have hf : A.valuation f < 1 := (A.valuation_lt_one_iff f).mp
    ((residue_eq_zero_iff f).mp g'.small)
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hm
  obtain ⟨hk,hkm⟩ := mem_fibre.mp hk
  have hk' := h.eqn k (fibre_sub _ _ _ (hr ▸ hk)) hkm
  have hw : 0 < A.valuation (α+β*A.subtype (x k)) := by
    apply A.valuation.pos_iff.mpr
    intro hz
    exact h.ne (by rw [← hk',Function.comp_apply,hz,zero_pow (by decide : 7 ≠ 0),zero_mul])
  have hv (i : ι) (hi : i ∈ t) (him : m i = 3) :
      A.valuation (α+β*A.subtype (x i)) < A.valuation (α+β*A.subtype (x k))*A.valuation d := by
    apply comparison hp hf hh hl hw
    have h₀ := h.eqn i (fibre_sub _ _ _ (ht ▸ hi)) him
    have h₁ := congrArg A.valuation (h₀.trans hk'.symm)
    rw [map_mul,map_pow,map_mul,map_pow,phase_value g ht hi him,phase_value g' hr hk hkm,he] at h₁
    exact h₁
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hn
  obtain ⟨hi,hmi⟩ := mem_fibre.mp hi
  obtain ⟨hj,hmj⟩ := mem_fibre.mp hj
  exact affine_bound (x i) (x j) (x k) α β
    (by rw [local_gap g hi hj hij]; exact hv _ hi hmi)
    (by rw [local_gap g hi hj hij]; exact hv _ hj hmj)

end J2.TwoFiftyFive.Triple
