module

public import J2.Residue.Ramify

/-! # A pole bound from vanishing below a given index on a finite cover -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {f g p : K[X]} {b n j N : ℕ}

/-- Unlike an exact order test this allows the coefficient at j to vanish. -/
theorem Expansion.ramified_bound (h : Expansion (expand K b f) (expand K b g) p n N)
    (hb : 0 < b) (hg : g ≠ 0)
    (hf : f ≠ 0) (hj : j ≤ N) (hw : X^j ∣ p) :
    b*g.rootMultiplicity 0+j ≤ b*f.rootMultiplicity 0+n := by
  obtain ⟨U,S,c,_,hu,he,ht⟩ := h.data
  have hU : U ≠ 0 := fun h => hu (by rw [h,eval_zero])
  have hx := pow_ne_zero n (X_ne_zero (R := K))
  have hr := (expand_ne_zero hb).mpr hf
  have hd := (expand_ne_zero hb).mpr hg
  have hs : S ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at he
    exact mul_ne_zero (mul_ne_zero hx hr) hU he
  have hl := xt_of_dvd hs ((dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hw (C c)) U)).mp
    ((pow_dvd_pow X hj).trans ht))
  have he' := congrArg natTrailingDegree he
  rw [natTrailingDegree_mul (mul_ne_zero hx hr) hU,natTrailingDegree_mul hx hr,
    natTrailingDegree_X_pow,xt_zero hu,natTrailingDegree_mul hd hs,
    ← row_order_zero,← row_order_zero (expand K b g),order_ramify hb hf,order_ramify hb hg] at he'
  omega

end J2.Residue
