module

public import J2.TwoFiftyFive.Triple.Powers

/-! # Exact factorization of each seventh-power weight at a residue class -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial IsLocalRing ClockReduction

open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {a d u : A} {i : ι}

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

def size (s : Finset ι) (m : ι → ℕ) := (∑ j ∈ s, exponent (m j))-2

theorem phase_scale (h : Resolved t x y (sign m) u a d)
    (ht : t ⊆ s) (hi : i ∈ t) (hm : m i = 3) :
    phase s x m i = d^size t m*(outer s t x m (x i)*phase t y m i) := by
  rw [phase,product_outer ht hi,product_affine _ a d h.scale hi,mul_left_comm]
  simp only [Function.comp_apply,hm,show exponent 3 = 2 from rfl]
  rfl

theorem phase_unit (h : Resolved t x y (sign m) u a d)
    {z : ResidueField A} (ht : t = fibre s (red x) z) (hi : i ∈ t) :
    IsUnit (outer s t x m (x i)*phase t y m i) := by
  have hz := (mem_fibre.mp (ht ▸ hi : i ∈ fibre s (red x) z)).2
  rw [← residue_ne_zero_iff_isUnit,map_mul,outer_same hz,phase,product_map]
  exact mul_ne_zero (ht.symm ▸ outer_ne s x m z) (phase_ne h.distinct hi)

theorem phase_factor (h : Resolved t x y (sign m) u a d)
    {z : ResidueField A} (ht : t = fibre s (red x) z) (hi : i ∈ t) (hm : m i = 3) :
    ∃ v : A, IsUnit v ∧ phase s x m i = d^size t m*v :=
  ⟨_,phase_unit h ht hi,phase_scale h (ht.symm ▸ fibre_sub _ _ _) hi hm⟩

end J2.TwoFiftyFive.Triple
