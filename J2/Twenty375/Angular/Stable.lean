module

public import J2.Twenty375.Angular.Normalized
public import J2.Twenty375.Angular.Read

/-! # A Frobenius-fixed scale invariant at the two heavy children -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial GD Ninefold

namespace Angular

variable {K : Type*} [Field K] {F G D U : K[X]} {c t : K} {i j m p : ℕ}

open Check

variable {σ τ : ℕ → K} {s : Check.Sum}

private theorem homogeneous
    (h : ∀ i ∈ primes, value τ i = value σ i*(value σ 2)⁻¹^weight i)
    (hw : s.all (fun t => weightOf primes weight 14 t.1 == some j) = true) :
    Check.eval τ s = Check.eval σ s*(value σ 2)⁻¹^j := by
  induction s with
  | nil => simp [Check.eval]
  | cons t s ih =>
    rw [List.all_cons,Bool.and_eq_true] at hw
    rw [Check.eval,Check.eval,weightOf_value h (beq_iff_eq.mp hw.1),ih hw.2]
    ring

variable [CharP K 53]

private theorem stable (hx : value σ 11 ≠ 0) (h : Zeroes σ system)
    (hw : s.all (fun t => weightOf primes weight 14 t.1 == some j) = true) :
    iterateFrobenius K 53 13 (Check.eval σ s*(value σ 2)⁻¹^j) =
      Check.eval σ s*(value σ 2)⁻¹^j := by
  rw [← homogeneous (fun _ => normal σ) hw,Check.map_eval]
  have he (i : ℕ) (hi : i ∈ primes) :
      value (iterateFrobenius K 53 13 ∘ norm σ) i =
        value σ i*(value σ 2)⁻¹^weight i := by
    rw [← map_value,normal_fixed hx h i hi,normal σ hi]
  rw [homogeneous he hw,homogeneous (fun _ => normal σ) hw]

private theorem scalar (a b d : K) (hb : b ≠ 0) (hd : d ≠ 0)
    (h₁ : iterateFrobenius K 53 13 (a*d^6) = a*d^6)
    (h₂ : iterateFrobenius K 53 13 ((22*b)*d^22) = (22*b)*d^22) :
    iterateFrobenius K 53 13 (a^11/b^3) = a^11/b^3 := by
  have hn : (22:K) ≠ 0 := by
    exact_mod_cast (Good.natCast_nonzero (by decide) (by decide) : ((22:ℕ):K) ≠ 0)
  rw [mul_assoc,map_mul,map_ofNat,mul_right_inj' hn] at h₂
  have he : a^11/b^3 = (a*d^6)^11/(b*d^22)^3 := by field_simp
  rw [he,map_div₀,map_pow,map_pow,h₁,h₂]

theorem fixed (h : Model F G) (hr : Root U F G)
    (hf : F.natDegree = 9) (hg : G.natDegree = 13) :
    U.coeff 6 ≠ 0 ∧ NinePair.defect F G ≠ 0 ∧
      iterateFrobenius K 53 13 ((U.coeff 6)^11/(NinePair.defect F G)^3) =
        (U.coeff 6)^11/(NinePair.defect F G)^3 := by
  obtain ⟨he,hb,D,hD⟩ := profile h hr hf hg
  obtain ⟨hx,hs,hl,hu,hh⟩ := hD.tables
  refine ⟨hu ▸ tail_ne hx hh,hb,scalar _ _ _ hb (inv_ne_zero (origin_ne hx hh)) ?_ ?_⟩
  · rw [← hu]
    exact stable hx hh (by decide +kernel)
  rw [he,← hs,← hl,show 22 = 9+13 from rfl,pow_add,mul_mul_mul_comm,map_mul,
    stable (s := small 9) hx hh (j := 9) (by decide +kernel),
    stable (s := large 13) hx hh (j := 13) (by decide +kernel)]

end Angular

end J2.Twenty375
