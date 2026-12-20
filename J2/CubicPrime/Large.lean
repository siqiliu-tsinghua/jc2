module

public import J2.CubicPrime.QuadTest
public import J2.CubicPrime.TripleTest
public import J2.CubicPrime.Lift

/-! # Two nonvanishing coefficients for a root of multiplicity sixteen -/

@[expose] public section
noncomputable section
namespace J2.CubicPrime
open Polynomial Good

variable {K : Type*} [Field K] {f g l H A B : K[X]} {a b c d : K}
    {p m n w i j u v : ℕ}

local notation "L" => Good.linear
open Check

theorem no_triple [CharP K 37] (ha : a ≠ 0) (hb : b ≠ 0)
    (hi : i = 6 ∨ i = 7) (hz : (L a^28*L b^13*L c).coeff i = 0)
    (ht : contract 37 (L a^26*L b^20*L c^30) = (L c).map (frobenius K 37)) : False := by
  have h1 := contract_one ht
  rw [show (L c).coeff 1 = c by simp [Good.linear,coeff_one]] at h1
  by_cases hc : c = 0
  · subst c
    rw [show L (0 : K) = 1 by simp [Good.linear],one_pow,mul_one,zero_pow
      (by decide : 37 ≠ 0)] at h1
    rw [show L (0 : K) = 1 by simp [Good.linear],mul_one] at hz
    have he : (L a^26*L b^20).coeff 37 = if (13:ℕ) = 1 then b^37 else 0 := h1
    rcases hi with rfl|rfl
    · exact ha (vanish_binary he hz bin37_26_6)
    exact ha (vanish_binary he hz bin37_26_7)
  have h2 := congrArg (fun f : K[X] => f.coeff 2) ht
  rw [coeff_contract (by decide),coeff_map,frobenius_def,
    show (L c).coeff 2 = 0 by simp [Good.linear,coeff_one],
    zero_pow (by decide : 37 ≠ 0)] at h2
  have hx := triple_rows ha hb hc h1 h2 hz
  have hv : value (xyz a b c) 2 = 0 := by
    rcases hi with rfl|rfl
    · exact hx.modPower test6
    exact hx.modPower test7
  rw [value_prime _ (by decide : Nat.Prime 2)] at hv
  exact ha hv

theorem row37 [CharP K 37] [IsAlgClosed K] (h : Large f g l) (hu : GD.Agree 37 (H*f) g)
    (hi : i = 6 ∨ i = 7) : H.coeff i ≠ 0 := by
  obtain ⟨a,b,T,hab,hT,hf,hg,ht⟩ := large h
  intro hz
  rw [coeff_quotient h.f0 hu (V := L a^28*L b^13*T) (by
    rw [hf,hg]
    convert frob_mul (p := 37) a (L a*L b^15*T^4) using 1
    ring) (by omega : i < 37)] at hz
  by_cases ha : a = 0
  · subst a
    have hd := h.dg
    rw [hg,show L (0 : K) = 1 by simp [Good.linear],one_mul] at hd
    rw [show L (0 : K) = 1 by simp [Good.linear],one_pow,one_mul] at ht hz
    exact no_first hab.symm hT hd (contract_one ht) hi hz
  have hd := h.df
  rw [hf] at hd
  have hd' := residual_degree ha hT hd
  by_cases hb : b = 0
  · subst b
    rw [show L (0 : K) = 1 by simp [Good.linear],one_pow,mul_one] at hz ht
    have hx := pair37_rows ha hT (by omega) hi hz ht
    have hv : value (Fifteen37.test a (T.coeff 1)) 2 = 0 := by
      rcases hi with rfl|rfl
      · exact hx.modPower quad6
      exact hx.modPower quad7
    rw [value_prime _ (by decide : Nat.Prime 2)] at hv
    exact ha hv
  rw [degree_linear hb] at hd'
  have hh := linear_form hT (by omega)
  rw [hh] at hz ht
  exact no_triple ha hb hi hz ht

theorem both37 [CharZero K] [IsAlgClosed K] : Both K 16 37 := by
  intro A B f g a J z j t hj hv
  refine both (i := 6+j/4) t (by omega) (by omega) (by omega) ?_ hv
  intro H ht
  refine lift (m := 16) (n := 21) (w := 27) (v := 33) t ht (by omega)
    rfl (by decide) (by decide) (by decide) (by decide) ?_
  intro E _ _ _ F G U T h hT
  exact row37 h hT (by omega)

end J2.CubicPrime
