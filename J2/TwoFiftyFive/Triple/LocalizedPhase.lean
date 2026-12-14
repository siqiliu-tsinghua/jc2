module

public import J2.TwoFiftyFive.Triple.LocalizedClock
public import J2.TwoFiftyFive.Triple.Linearize

/-! # The seventh power law through order three in the local coordinate -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial IsLocalRing ClockReduction

open scoped Classical

variable {K ι R : Type*} [Field K] [CommRing R] {A : ValuationSubring K}
    {s t : Finset ι} {x y : ι → A} {m : ι → ℕ} {a b d u η : A}

variable (o : Exterior s t x m a d b η) (φ : A →+* R) (ht : (φ η)^4 = 0)
include o ht

theorem Exterior.outer_eq (hd : Resolved t x y (sign m) u a d) {i : ι} (hi : i ∈ t) :
    φ (outer s t x m (x i)) = φ (a-b)^3 * (1+φ η*φ (y i))^3 := by
  rw [outer,map_prod,← mul_pow,← o.power,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [map_pow,map_sub,o.equal φ ht j hj,hd.scale i hi,o.scale,map_add,map_mul,map_mul,map_sub]
  ring

theorem Exterior.phase [Nontrivial R] {l : A} (hd : Resolved t x y (sign m) u a d)
    (hs : Shape t m 4 1 0 4) (hp : ExactPowers s t x y m 1 l) :
    let f := part t (φ ∘ y) m
    ∃ w, f 3 ∣ liftedPhase (f 3) (f 2) (φ l) (φ η) - C w := by
  obtain ⟨v,hv⟩ := hp
  have hu : IsUnit (φ (a-b)^3) := (o.unit.map φ).pow _
  obtain ⟨q,hq⟩ := hu.exists_right_inv
  refine ⟨φ v*q,?_⟩
  have hi (i : ι) (hi : i ∈ t) (j : ι) (hj : j ∈ t) (he : i ≠ j) :
      IsUnit ((φ ∘ y) i - (φ ∘ y) j) := by
    rw [Function.comp_apply,Function.comp_apply,← map_sub]
    apply IsUnit.map
    rw [← residue_ne_zero_iff_isUnit,map_sub]
    exact sub_ne_zero.mpr (fun h => he (hd.distinct hi hj h))
  apply sites_dvd (fun i h j h' => hi i (mem_fibre.mp h).1 j (mem_fibre.mp h').1)
  intro i hit
  obtain ⟨hit,hm⟩ := mem_fibre.mp hit
  have hl : part t (φ ∘ y) m 1 = 1 :=
    as_one (part_monic ..) ((part_degree ..).trans hs.singles)
  have hz := congrArg φ (hv i hit hm)
  rw [map_mul,map_pow,map_add,map_one,map_mul,map_mul,o.outer_eq φ ht hd hit,
    Triple.phase,product_map] at hz
  rw [show weightProduct t (φ ∘ y) (exponent ∘ m) i = _ from phase_triple hs.upper _ hit hm,
    hl,eval_one,one_pow,mul_one] at hz
  simp only [liftedPhase,cubicShift,eval_sub,eval_mul,eval_pow,eval_add,
    eval_one,eval_X,eval_C,Function.comp_apply]
  apply sub_eq_zero.mpr
  apply hu.mul_right_inj.mp
  rw [mul_left_comm _ (φ v),hq,mul_one,← hz]
  simp only [Function.comp_apply]
  ring

end J2.TwoFiftyFive.Triple
