module

public import J2.ThreeNinetyFive.SevenCert
public import J2.ThreeNinetyFive.SevenRows

/-! # Incompatible Frobenius actions on the two parameters -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive.Seventh
open SevenEight Check Check.Packed

variable {K : Type*} [Field K] [CharP K 47]
    {σ : ℕ → K} {x : K}

open SevenEight.Layers

local instance : Fact (Nat.Prime 47) := ⟨by decide⟩

def φ (K : Type*) [Field K] [CharP K 47] := iterateFrobenius K 47 42

theorem fixed_lead (h : Solution σ cornerRows) (ha : value σ (code 7 0 6) = 1)
    (hv : value σ (code 7 0 2) ≠ 0) : φ K (value σ lead) = value σ lead := by
  obtain ⟨hz,hb⟩ := start h ha hv
  have he := read_ok σ key 64 relation
  rw [hz] at he
  have hf : φ K (value σ key) = value σ key := by
    rw [φ,iterateFrobenius_def]
    exact (verify_ok he (variable_word _) parameter_ok).symm
  obtain ⟨t,ht⟩ : ∃ t, (lead,[(1,t)]) ∈ layer0 :=
    ⟨3914670791453834253921390667192959652051643501129648324196387275383126893802,by decide +kernel⟩
  have hh := hb _ ht
  rw [unpack_cons,value_one,one_mul,show Check.eval σ (unpack key []) = 0 from rfl,add_zero] at hh
  rw [← hh,fixed_digits _ hf]

theorem separate (hq : 5*x^4-22*x^3+44*x^2-22*x+5 = 0) : φ K (x^4) ≠ x^4 := by
  have h₄ : (47:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 47
  have he : Encodes x (byte 32 21897156869) 0 := by
    have hh := (constant x 5).add ((variable_word x).mul
      ((constant x 25).add ((variable_word x).mul
      ((constant x 44).add ((variable_word x).mul
      ((constant x 25).add ((variable_word x).mul
      ((constant x 5).add ((variable_word x).mul (word_zero x))))))))))
    norm_num at hh
    convert hh using 1
    · decide +kernel
    linear_combination -hq-(x+x^3)*h₄
  have hi : φ K x*x = 1 := by
    rw [φ,iterateFrobenius_def,← pow_succ]
    exact (powers_ok (by decide) he (word_one x) ratio_ok).symm
  intro hx
  rw [map_pow] at hx
  have h₈ : x^8 = 1 := by
    rw [show 8=4+4 from rfl,pow_add]
    calc
      _ = (φ K x*x)^4 := by rw [mul_pow,hx]
      _ = 1 := by rw [hi,one_pow]
  apply one_ne_zero (α := K)
  linear_combination
    (24*x^7+24*x^5+7*x^4+40*x^3+32*x^2+40*x+7)*hq +
    (21*x^3+11*x^2+46*x+34)*h₈ -
    x^2*(3*x^9-11*x^8+26*x^7-21*x^6+26*x^5-20*x^4+26*x^3-6*x^2+23*x-9)*h₄

end J2.ThreeNinetyFive.Seventh
