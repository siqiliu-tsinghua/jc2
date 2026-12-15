module

public import J2.FivePair.Stationary

/-! # A pair of fivefolds cannot satisfy the local Jacobian identity -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

variable {L M H U V W : Plane K → K}

variable {A D T U₀ V₀ f₀ g₀ : K[X]} {u₀ : K}

theorem top_row (hp : Low 20 P) (hb : border P = f^4) (hf : f = X^5*T)
    (hd : t*(derivative T).eval 0 = -(5+b)*T.eval 0) :
    t*(coeffX (side 20 P) 3).coeff 21 = -4*(5+b)*T.eval 0^4 := by
  rw [read_row hp,ite_eq_left (by decide),ite_eq_left (by decide)]
  change t*(slice P 21).coeff 0 = _
  rw [coeff_zero_eq_eval_zero,slice_border,hb,hf,mul_pow,← pow_mul]
  change t*(X^20*T^4).coeff (1+20) = _
  rw [coeff_X_pow_mul]
  have h := coeff_derivative (T^4) 0
  rw [coeff_zero_eq_eval_zero] at h
  norm_num [derivative_pow,map_ofNat] at h
  rw [← h]
  linear_combination 4*T.eval 0^3*hd

theorem third_gaps (hp : Low 20 P) (hq : Low 25 Q) :
    X ∣ coeffX (side 20 P) 3 ∧ X^2 ∣ coeffX (side 25 Q) 3 := by
  constructor
  · apply X_dvd_iff.mpr
    rw [read_row hp,ite_eq_left (by decide),ite_eq_right (by decide)]
  · apply X_pow_dvd_iff.mpr
    intro i hi
    interval_cases i <;> rw [read_row hq,ite_eq_left (by decide),ite_eq_right (by decide)]

theorem PairRows.exclude [CharZero K] [IsAlgClosed K]
    (h : PairRows P Q R f J t L M H U V W) : False := by
  obtain ⟨h₉,T,b,hT,hb,hs⟩ := h.symmetric
  obtain ⟨f₀,g₀,a,c,d,e,v,ang,hn⟩ := angular h.data h.left (T := T) (by simpa using hT)
  have ht := h.leading.2.1
  rw [(h.zero.measure ang hn).1] at ht
  have hz := h.zero
  simp only [center,map_zero,add_zero,subst_id] at ang hz
  obtain ⟨α,β,hα,hβ⟩ := correction hz.first hz.second h.data.equation h.data.jn ang
  obtain ⟨hd,hr⟩ := hz.fixed h.low.1 h₉ α β
  obtain ⟨h₁,h₂,hp,hq⟩ := first_fixed hz.first hz.second α β hα hβ
  rw [← h₁,← h₂] at ang
  have hp' := move_low (m := 20) hz.first α
  have hq' := move_low (adjust_low hz.first hz.second β) α
  have hc := side_source hp' hq' (move_source h.data.equation α β)
  obtain ⟨hl,hu⟩ := third_gaps hp' hq'
  have htop := top_row hp' (by rw [move_border,h.data.first]) hT hs
  exact stationary ang (by norm_num [h.data.jn]) hn hc hp hq hd hr
    (degree hp' 3) hl hu hb htop ht

end J2.FivePair
