module

public import J2.TwoFiftyFive.Triple.Exterior
public import J2.TwoFiftyFive.Triple.Quartic

/-! # The exact clock through order three in the local coordinate -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial IsLocalRing ClockReduction

open scoped Classical

variable {K ι R : Type*} [Field K] [CommRing R] {A : ValuationSubring K}
    {s t : Finset ι} {x y : ι → A} {m : ι → ℕ} {a b d u η : A}

theorem scaled_numerator (g : Configuration s x (sign m) u 11)
    (hd : Resolved t x y (sign m) u a d) (ht : t ⊆ s) (hn : t.card = 9) :
    ∃ q : A, numerator t y (sign m) * (sites (s \ t) x).comp (C a+C d*X) +
      C d*sites t y * (numerator (s \ t) x (sign m)).comp (C a+C d*X) = C q := by
  have h₀ := g.signed.numerator_eq g.distinct (by rw [g.count]; decide)
  obtain ⟨q,_,hq⟩ := hd.size
  rw [← Finset.union_sdiff_of_subset ht,numerator_union x _ Finset.disjoint_sdiff,hq,map_mul] at h₀
  have he := congrArg (fun P : Polynomial A => P.comp (C a+C d*X)) h₀
  simp only [add_comp,mul_comp,C_comp,numerator_affine t x y _ a d hd.scale,
    sites_affine t x y a d hd.scale,hn] at he
  refine ⟨q,?_⟩
  apply mul_left_cancel₀ (show C (d^(9-1)) ≠ (0 : Polynomial A) from
    C_ne_zero.mpr (pow_ne_zero _ hd.ne))
  rw [← he,show d^9=d^(9-1)*d from pow_succ d 8,map_mul]
  ring

theorem map_numerator (φ : A →+* R) (t : Finset ι) (y : ι → A) (w : ι → ℤ) :
    (numerator t y w).map φ = numerator t (φ ∘ y) w := by
  simp only [numerator,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_intCast,
    map_intCast,sites_map]

variable (o : Exterior s t x m a d b η) (φ : A →+* R) (ht : (φ η)^4 = 0)
include o ht

theorem Exterior.equal (j : ι) (hj : j ∈ s \ t) : φ (x j) = φ b := by
  obtain ⟨q,hq⟩ := o.close j hj
  rw [← sub_eq_zero,← map_sub,hq,map_mul,map_pow,ht,zero_mul]

theorem Exterior.sites {r : Finset ι} (hr : r ⊆ s \ t) :
    ((sites r x).comp (C a+C d*X)).map φ = (C (φ (a-b))*(1+C (φ η)*X))^r.card := by
  rw [ClockReduction.sites,prod_comp,Polynomial.map_prod,← Finset.prod_const]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [sub_comp,C_comp,X_comp,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_X,Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,
    o.equal φ ht j (hr hj),o.scale,map_mul,map_sub,map_mul,map_sub]
  ring

theorem Exterior.numerator [CharP R 11] :
    ((numerator (s \ t) x (sign m)).comp (C a+C d*X)).map φ = 0 := by
  let H := (C (φ (a-b))*(1+C (φ η)*X))^2
  have he : ((ClockReduction.numerator (s \ t) x (sign m)).comp (C a+C d*X)).map φ =
      C ((∑ j ∈ s \ t, sign m j : ℤ) : R)*H := by
    rw [ClockReduction.numerator,sum_comp,Polynomial.map_sum,Int.cast_sum,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_comp,C_comp,Polynomial.map_mul,Polynomial.map_C,map_intCast,
      o.sites φ ht (Finset.erase_subset _ _),Finset.card_erase_of_mem hj,o.card]
  rw [he,o.weight,Int.cast_neg,Int.cast_ofNat]
  have hp : (11:R) = 0 := by exact_mod_cast (CharP.cast_eq_zero R 11)
  rw [hp,neg_zero,map_zero,zero_mul]

theorem Exterior.clock [CharP R 11] (g : Configuration s x (sign m) u 11)
    (hd : Resolved t x y (sign m) u a d) (hs : Shape t m 4 1 0 4) :
    let f := part t (φ ∘ y) m
    ∃ w, bracket (f 3) (f 2) (f 1) (f 0)*cubicShift (φ η) = C w := by
  obtain ⟨q,hq⟩ := scaled_numerator g hd o.sub hs.nine.1
  have he := congrArg (Polynomial.map φ) hq
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,
    o.numerator φ ht,mul_zero,add_zero,map_numerator,(factored _ hs.upper).2,
    o.sites φ ht (Finset.Subset.refl _),o.card,mul_pow,← map_pow] at he
  obtain ⟨v,hv⟩ := ((o.unit.map φ).pow 3).exists_right_inv
  refine ⟨φ q*v,?_⟩
  rw [map_mul,← he,mul_assoc,mul_right_comm,← map_mul,hv,map_one,one_mul]
  rfl

end J2.TwoFiftyFive.Triple
