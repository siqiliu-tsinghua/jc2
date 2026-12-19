module

public import J2.ThreeEightyFour.WheelFirst
import J2.Poles.NestedSplit
import J2.Approx.DoubleTerm

/-! # The inner clock forces a nonzero first row -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

omit [IsAlgClosed K] in
theorem binomial (h : Clock 20 12 (X^6+C a) L 1) (ha : a ≠ 0) : False := by
  have hd : L.natDegree < 13 := by
    by_contra! hn
    have he := h.degree (by rw [natDegree_X_pow_add_C];decide) (by omega)
    rw [natDegree_X_pow_add_C] at he
    omega
  have he : C 120*(X^5*L)-C 12*(X^6*derivative L)-C (12*a)*derivative L = X^6+C a := by
    have ht := h.eqn
    norm_num [derivative_X_pow,map_ofNat] at ht
    norm_num [map_ofNat]
    linear_combination ht
  have h₀ := congrArg (fun f : K[X] => f.coeff 0) he
  have h₆ := congrArg (fun f : K[X] => f.coeff 6) he
  have h₁ := congrArg (fun f : K[X] => f.coeff 12) he
  simp only [coeff_sub,coeff_add,coeff_C_mul] at h₀ h₆ h₁
  norm_num [coeff_X_pow_mul',coeff_derivative,
    coeff_C,coeff_X_pow,coeff_eq_zero_of_natDegree_lt hd] at h₀ h₆ h₁
  have h₇ : L.coeff 7 = 0 := by linear_combination h₁/36
  rw [h₇] at h₆
  apply ha
  linear_combination -(9*h₀+a*h₆)/10

omit [CharZero K] [IsAlgClosed K] in
theorem three_times (s u : K) :
    ((X^6+C s*X^3+C u)^3).coeff 15 = 3*s := by
  have he : (X^6+C s*X^3+C u)^3 =
      X^18 + C (3*s)*X^15 + C (3*u+3*s^2)*X^12 + C (6*s*u+s^3)*X^9 +
      C (3*u^2+3*u*s^2)*X^6 + C (3*s*u^2)*X^3 + C (u^3) := by
    norm_num [map_ofNat];ring
  rw [he]
  simp only [coeff_add,coeff_C_mul,coeff_C]
  norm_num [coeff_X_pow,coeff_C]

theorem Inner.nonzero (h : Inner P Q H L) : coeffX P 1 ≠ 0 := by
  let g := GD.unitLeading (col H)
  obtain ⟨α,β,J',_,_,F⟩ := normalized_child h.chart h.tie h.cut h.split
  have he : g = expand K 3 L := by rw [show g = _ from h.orbit.split,pow_zero,one_mul]
  have hm : L.Monic := by
    have ht : g.Monic := F.monic
    rw [Monic,he,leadingCoeff_expand h.orbit.pp] at ht
    exact ht
  have hd : L.natDegree = 2 := by rw [← Opposite.masses_total,h.masses];decide
  have hc : L.coeff 2 = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
  have hl : L = X^2+C (L.coeff 1)*X+C (L.coeff 0) := by
    ext k
    by_cases hk : k ≤ 2
    · interval_cases k <;> norm_num [hc,coeff_C_mul,coeff_X,coeff_X_pow]
    simp [coeff_eq_zero_of_natDegree_lt (show L.natDegree < k by omega),
      coeff_C_mul,coeff_X,coeff_C,show k ≠ 0 by omega,show 1 ≠ k by omega,show k ≠ 2 by omega]
  have hg : g = X^6+C (L.coeff 1)*X^3+C (L.coeff 0) := by
    rw [he]
    conv_lhs => rw [hl]
    rw [map_add,map_add,map_pow,map_mul,expand_X,expand_C,expand_C,← pow_mul]
  intro hn
  have hp : C α * initialCol P 1 3 18 = g^3 := by
    have ht := F.first
    rw [map_mul,border_C] at ht
    exact ht
  have ht := congrArg (fun A : K[X] => A.coeff 15) hp
  change (C α * _).coeff _ = (g^3).coeff _ at ht
  rw [coeff_C_mul,h.tie.first.initial_entry h.tie.bp (i := 1) (by decide),
    ← coeffX_coeff,hn,coeff_zero,mul_zero,hg,three_times] at ht
  have hs := (mul_eq_zero.mp ht.symm).resolve_left (by norm_num)
  obtain ⟨S,hS⟩ := F.clock
  change Clock 20 12 g S 1 at hS
  rw [hg,hs,map_zero,zero_mul,add_zero] at hS
  exact binomial hS (by rw [coeff_zero_eq_eval_zero];exact h.orbit.nz)

end J2.ThreeEightyFour.Wheel
