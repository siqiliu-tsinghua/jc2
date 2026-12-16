module

public import J2.PureSevens.Rows
public import J2.GD.Jet.Truncate

/-! # The fourth coefficient of the square root and the normalized seventh-order law -/

@[expose] public section
noncomputable section
namespace J2.PureSevens
open Polynomial Check Good GD OneSixtyEight.Seven TwoTwentyEight

variable {K : Type*} [Field K] {a b c d e u v w r s t z J : K}
  {f g l A B R : K[X]} {m n p q i j : ℕ} {σ : ℕ → K}

variable [CharZero K]

theorem normalize (h : Terminal 2 3 7 2 17 A B f g u (2*J)) (hJ : J ≠ 0)
    (hr : R.degree < 14) (he : R.coeff 13 = v*A.coeff 14) (hd : A ∣ B-R) :
    ∃ σ, Frame σ ∧ value σ 257 = value σ 263 ∧
      v^17*u^3*(value σ 101*value σ 197)^4 = J^4*value σ 257^17 := by
  obtain ⟨l,hl,hl'⟩ := jet_truncate (f := f) 1 (by decide : 0 < 2) (by decide : 0 < 8)
    (by rw [← coeff_zero_eq_eval_zero,h.small.base])
  have ht := h.small.bracket h.large (pow_ne_zero _ h.unit) (pow_ne_zero _ h.unit)
    h.bp h.da.le h.db.le (m := 3) (n := 2) rfl (s := 17) rfl h.eqn
  have hb : theta 3 2 f g = C (J/u^5)*X^17 := by
    rw [ht]
    congr 2
    push_cast
    field_simp [h.unit]
  have hw := (h.jet.lower (by decide : 8 ≤ 17)).quotient hl (p := 1) (j := 1) rfl
  rw [pow_one,pow_one] at hw
  have hs := sheet h.small.low h.large.low hl'
  have hn := div_ne_zero hJ (pow_ne_zero 5 h.unit)
  have h₀ := ((hs 1).frame h.small.base h.large.base hb hw hn one_ne_zero).1
  have h₄ : l.coeff 4 ≠ 0 := by
    have he := h₀.fourth
    rw [(hs 1).z.2 4 (by decide),one_pow,one_mul] at he
    exact he
  have h₅ : l.coeff 5 ≠ 0 := by
    have he := h₀.fifth
    rw [(hs 1).z.2 5 (by decide),one_pow,one_mul] at he
    exact he
  let s := l.coeff 4/l.coeff 5
  have hs' : s ≠ 0 := div_ne_zero h₄ h₅
  obtain ⟨hf,hg⟩ := (hs s).frame h.small.base h.large.base hb hw hn hs'
  have hv := h.coefficient (j := 1) (d := 4) (p := 1) (w := 0) (by decide)
    (by decide) (by decide) rfl rfl hr (by simpa using he) (by simpa using hd)
    (hl.lower (by decide))
  have hv' : v = u*l.coeff 4 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h.unit)
    linear_combination -hv
  refine ⟨_,hf,?_,?_⟩
  · change value _ (label (32+4)) = value _ (label (32+5))
    rw [(hs s).z.2 4 (by decide),(hs s).z.2 5 (by decide),pow_succ s 4,mul_assoc,
      show s*l.coeff 5 = l.coeff 4 from div_mul_cancel₀ _ h₅]
  change v^17*u^3*(_)^4 = J^4*value _ (label (32+4))^17
  rw [(hs s).z.2 4 (by decide),hg,hv']
  field_simp [h.unit]

end J2.PureSevens
