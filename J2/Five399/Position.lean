module

public import J2.Five399.Pair

/-! # The constraint imposed by opposite weighted amplitudes -/

@[expose] public section
noncomputable section
namespace J2.Five399
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] [CharZero K] in
theorem head (ho : Orbits f l 4 1) (he : l = pair a b^5*L) (hz : z^4 = a) :
    amplitude f 5 z = 4^5*a^4*(a-b)^5*L.eval a := by
  obtain ⟨T,ht,hs⟩ : ∃ T : K[X], X^4-C a = (X-C z)*T ∧ T.eval z = 4*z^3 := by
    refine ⟨X^3+C z*X^2+C z^2*X+C z^3,?_,?_⟩
    · rw [← hz,map_pow]
      ring
    simp
    ring
  have hf : f = (X-C z)^5*(X*(T*(X^4-C b))^5*expand K 4 L) := by
    rw [ho.split,pow_one,he,pair,map_mul,map_pow,map_mul,map_sub,map_sub,expand_X,
      expand_C,expand_C,ht]
    ring
  rw [amplitude_factor hf,eval_mul,eval_mul,eval_X,eval_pow,eval_mul,hs,eval_sub,
    eval_pow,eval_X,eval_C,expand_eval,← hz]
  ring

variable {g₀ : K → K}

omit [IsAlgClosed K] [CharZero K] in
theorem Balance.at_root (h : Balance f l g₀ J) (ho : Orbits f l 4 1)
    (he : l = pair a b^5*L) (ha : l.rootMultiplicity a = 5) :
    4^6*(g₀ a)^4*(a-b)^5*(a^2*L.eval a) = -(2*J) := by
  obtain ⟨z,hz,hw⟩ := h.heavy a ha
  have hn : a ≠ 0 := by
    intro ht
    rw [ht] at ha
    exact ho.nz ((rootMultiplicity_pos ho.ne).mp (by rw [ha]; decide : 0 < l.rootMultiplicity 0))
  rw [head ho he hz] at hw
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination hw

omit [IsAlgClosed K] in
theorem Balance.position (h : Balance f l g₀ J) (hj : J ≠ 0) (ho : Orbits f l 4 1)
    (ha : l.rootMultiplicity a = 5) (hb : l.rootMultiplicity b = 5) (hne : b ≠ a)
    (hd : L.natDegree = 2) (he : l = pair a b^5*L) :
    a^2*L.eval a+b^2*L.eval b = 0 := by
  have hv := h.cancel ho.ne ha hb hne hd he
  have h₁ := h.at_root ho he ha
  have h₂ := h.at_root ho (b := a) (by rwa [show pair b a = pair a b from mul_comm _ _]) hb
  rw [show g₀ b = -g₀ a by linear_combination hv] at h₂
  apply mul_left_cancel₀ (show 4^6*(g₀ a)^4*(a-b)^5 ≠ 0 from
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 (h.nonzero hj ho.ne ho.nz ha)))
      (pow_ne_zero 5 (sub_ne_zero.mpr hne.symm)))
  rw [mul_zero]
  linear_combination h₁-h₂

end J2.Five399
