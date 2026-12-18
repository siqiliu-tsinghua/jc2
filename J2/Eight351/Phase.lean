module

public import J2.Eight351.Counts
public import J2.TripleClock.Base

/-! # Products of node differences under normalization and reduction -/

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

abbrev phase {B : Type*} [CommRing B] (s : Finset ι) (x : ι → B) (m : ι → ℕ) (i : ι) :=
  weightProduct s x (exponent ∘ m) i

def Balanced (s : Finset ι) (x : ι → K) (m : ι → ℕ) :=
  ∃ c, ∀ i ∈ s, m i = 8 → ∃ k, label k ∧ k*phase s x m i = c

theorem Balanced.affine {x y : ι → K} (h : Balanced s x m) (u d : K) (hd : d ≠ 0)
    (he : ∀ i ∈ s, x i = u+d*y i) : Balanced s y m := by
  obtain ⟨c,h⟩ := h
  refine ⟨c/d^size s m,fun i hi hm => ?_⟩
  obtain ⟨k,hk,hx⟩ := h i hi hm
  refine ⟨k,hk,?_⟩
  rw [phase,product_affine _ _ _ he hi] at hx
  simp only [Function.comp_apply,hm,show exponent 8 = 3 from rfl] at hx
  rw [eq_div_iff (pow_ne_zero _ hd)]
  unfold phase size
  linear_combination hx

variable {A : ValuationSubring K} {x y : ι → A} {a d u : A} {z : ResidueField A}

def outer (s t : Finset ι) (x : ι → A) (m : ι → ℕ) (z : A) :=
  ∏ j ∈ s \ t, (z-x j)^exponent (m j)

theorem outer_same {z : ResidueField A} (hi : red x i = z) :
    residue A (outer s t x m (x i)) =
      ∏ j ∈ s \ t, (z-red x j)^exponent (m j) := by
  simp only [outer,map_prod,map_pow,map_sub]
  rw [show residue A (x i) = z from hi]
  rfl

theorem outer_ne (s : Finset ι) (x : ι → A) (m : ι → ℕ) (z : ResidueField A) :
    (∏ j ∈ s \ fibre s (red x) z, (z-red x j)^exponent (m j)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr (fun j hj => pow_ne_zero _ (sub_ne_zero.mpr ?_))
  rw [Finset.mem_sdiff] at hj
  exact fun e => hj.2 (mem_fibre.mpr ⟨hj.1,e.symm⟩)

theorem phase_ne {F : Type*} [Field F] {v : ι → F}
    (hv : Set.InjOn v t) (hi : i ∈ t) : phase t v m i ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr (fun j hj => pow_ne_zero _ (sub_ne_zero.mpr ?_))
  rw [Finset.mem_erase] at hj
  exact fun he => hj.1 (hv hj.2 hi he.symm)


theorem phase_scale (h : Resolved t x y (sign m) u a d)
    (ht : t ⊆ s) (hi : i ∈ t) (hm : m i = 8) :
    phase s x m i = d^size t m*(outer s t x m (x i)*phase t y m i) := by
  rw [phase,product_outer ht hi,product_affine _ a d h.scale hi,mul_left_comm]
  simp only [Function.comp_apply,hm,show exponent 8 = 3 from rfl]
  rfl

theorem phase_unit (h : Resolved t x y (sign m) u a d)
    {z : ResidueField A} (ht : t = fibre s (red x) z) (hi : i ∈ t) :
    IsUnit (outer s t x m (x i)*phase t y m i) := by
  have hz := (mem_fibre.mp (ht ▸ hi : i ∈ fibre s (red x) z)).2
  rw [← residue_ne_zero_iff_isUnit,map_mul,outer_same hz,phase,product_map]
  exact mul_ne_zero (ht.symm ▸ outer_ne s x m z) (phase_ne h.distinct hi)

theorem phase_factor (h : Resolved t x y (sign m) u a d)
    {z : ResidueField A} (ht : t = fibre s (red x) z) (hi : i ∈ t) (hm : m i = 8) :
    ∃ v : A, IsUnit v ∧ phase s x m i = d^size t m*v :=
  ⟨_,phase_unit h ht hi,phase_scale h (ht.symm ▸ fibre_sub _ _ _) hi hm⟩

theorem phase_value (g : Resolved t x y (sign m) u a d) {z : ResidueField A}
    (ht : t = fibre s (red x) z) (hi : i ∈ t) (hm : m i = 8) :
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

end Reduction

end J2.Eight351
