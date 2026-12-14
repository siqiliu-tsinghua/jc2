module

public import J2.TwoTwentyEight.Reduction

/-! # The split quadratic and the 25 possible relative scales -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Good IsLocalRing

open Angular

def model (K : Type*) [Field K] : Polynomial K := X^2+554*X+1220

def ratio (i j : Fin 5) : ℕ :=
  ([[4732,2031,2232,894,3308],
   [2903,4732,1207,3064,1389],
   [1979,1265,4732,1170,1787],
   [4314,2810,3456,4732,770],
   [4529,1230,294,871,4732]][i.val]!)[j.val]!

theorem ratio_table (i j : Fin 5) :
    ((mark j).p7:ZMod 5189)*(mark j).q10*1775^5 ≠ 0 ∧
    ((mark j).p7:ZMod 5189)*(mark j).q10*1775^5*ratio i j =
      (mark i).p7*(mark i).q10*(-1220)^5 := by
  revert i j
  decide +kernel

variable {K : Type*} [Field K]

theorem ratio_ok [CharP K 5189] (i j : Fin 5) :
    ((mark j).p7:K)*(mark j).q10*1775^5 ≠ 0 ∧
    ((mark j).p7:K)*(mark j).q10*1775^5*ratio i j =
      (mark i).p7*(mark i).q10*(-1220)^5 := by
  let : Fact (Nat.Prime 5189) := ⟨ClockSystem.split_prime⟩
  let φ := ZMod.castHom (dvd_refl 5189) K
  obtain ⟨hn,he⟩ := ratio_table i j
  have h₁ := φ.injective.ne hn
  have h₂ := congrArg φ he
  simp only [map_mul,map_pow,map_neg,map_natCast,map_ofNat,map_zero] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem model_left : (model K).eval 0 = 1220 := by simp [model]
theorem model_right : (model K).eval 1 = 1775 := by norm_num [model]

variable {A : ValuationSubring K} [CharP (ResidueField A) 5189] {a b r : K}
    {σ τ : ℕ → K} {M : Polynomial K} {i j : Fin 5}

theorem redModel (he : M = C b⁻¹*quadratic a b) (ha : Red A a 60) (hb : Red A b 4215) :
    RedPoly A M (model (ResidueField A)) := by
  have hp : (5189:ResidueField A) = 0 := CharP.cast_eq_zero _ 5189
  have hn : (4215:ResidueField A) ≠ 0 := by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 5189]; decide
  have hv : Red A b⁻¹ 1220 := (Red.one A).solve hb hn (mul_inv_cancel₀ (hb.ne hn))
    (by linear_combination 991*hp)
  have hl : Red A (b⁻¹*a) 554 := by
    have hh : (1220:ResidueField A)*60 = 554 := by linear_combination 14*hp
    exact hh ▸ hv.mul ha
  rw [show M = X^2+C (b⁻¹*a)*X+C b⁻¹ by
    rw [he,quadratic,map_mul _ b⁻¹ a]
    have hc : C b⁻¹*C b = (1:Polynomial K) := by rw [← map_mul,inv_mul_cancel₀ (hb.ne hn),map_one]
    linear_combination X^2*hc]
  unfold model
  rw [← map_ofNat C (n := 554),← map_ofNat C (n := 1220)]
  exact (((RedPoly.var A).pow 2).add (hl.const.mul (RedPoly.var A))).add hv.const

theorem redRatio (hm : RedPoly A M (model (ResidueField A)))
    (hs : Read A σ i) (ht : Read A τ j)
    (he : Check.value σ 101*Check.value σ 197*(-M.eval 0)^5 =
        Check.value τ 101*Check.value τ 197*(M.eval 1)^5*r^17) :
    ∃ s, Red A r s ∧ s^17 = ratio i j := by
  have h₀ := hm.eval (Red.zero A)
  have h₁ := hm.eval (Red.one A)
  rw [model_left] at h₀
  rw [model_right] at h₁
  obtain ⟨hn,hr⟩ := ratio_ok (K := ResidueField A) i j
  exact (((hs.p7.mul hs.q10).mul (h₀.neg.pow 5)).solve
    ((ht.p7.mul ht.q10).mul (h₁.pow 5)) hn he.symm hr).root (by decide)

end J2.TwoTwentyEight
