module

public import J2.ThreeEightyNine.SevenFourth
public import J2.Good.Closed
public import J2.GD.TerminalValue
public import J2.GD.Jet.Truncate

/-! # The fourth coefficient of the cubic root at a sevenfold point -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Seven
open Polynomial Good

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {A B R f g u : K[X]} {a J : K}

theorem fourth_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (U : R[X]) : fourth (U.map φ) = φ (fourth U) := by
  simp only [fourth,coeff_map,map_sub,map_add,map_mul,map_pow,map_ofNat]

omit [CharZero K] [IsAlgClosed K] in
theorem fourth_dilate (a : K) (f : K[X]) : fourth (dilate a f) = fourth f*a^4 := by
  simp only [fourth,coeff_dilate]
  ring

theorem unit (t : GD.Terminal 3 7 7 3 23 A B f g a J) : fourth f ≠ 0 := by
  obtain ⟨j,hj,heq⟩ := t.bracket
  obtain ⟨O,hp⟩ := Good.over_prime K (by decide : Nat.Prime 23)
  let := Good.closed_residue O
  let φ := IsLocalRing.residue O
  obtain ⟨d,F,G,W,_,hF,_,hs⟩ := PrimeCorner.reduce (m := 7) (n := 3)
    (p := 23) (d := 7) (e := 16) (w := 26) (v := 19)
    (by decide) (by decide) rfl (by decide) t.small.base t.large.base
    (by have := t.small.low; omega) (by have := t.large.low; omega) (by decide) hj heq φ
  intro hz
  have h₀ : fourth F = 0 := by
    apply O.subtype_injective
    rw [← fourth_map,hF,fourth_dilate,hz,zero_mul,map_zero]
  exact (Special.classify hs).nonzero (by rw [fourth_map,h₀,map_zero])

omit [IsAlgClosed K] in
theorem jet_fourth (h : GD.Jet 1 3 5 f u) : 243*u.coeff 4 = fourth f := by
  have h₀ : u.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  have e1 := h.recurrence 1 (by decide)
  have e2 := h.recurrence 2 (by decide)
  have e3 := h.recurrence 3 (by decide)
  have e4 := h.recurrence 4 (by decide)
  norm_num [Finset.sum_range_succ,h₀] at e1 e2 e3 e4
  unfold fourth
  linear_combination (81/4)*e4 - 18*f.coeff 1*e3 +
    (15*f.coeff 1^2 - (27/2)*f.coeff 2)*e2 + (15*f.coeff 1*f.coeff 2 - 10*f.coeff 1^3)*e1

theorem no_gap (t : GD.Terminal 3 7 7 3 23 A B f g a J)
    (hR : R.degree < 42) (hr : R.coeff 41 = 0) (hd : A^2 ∣ X^4*B-R) : False := by
  obtain ⟨u,hu,_⟩ := GD.jet_truncate (f := f) 1 (by decide : 0 < 3) (by decide : 0 < 5)
    (by rw [← coeff_zero_eq_eval_zero,t.small.base])
  have hz := t.missing (j := 2) (p := 1) (d := 4) (w := 4)
    (by decide) (by decide) (by decide) rfl rfl hR hr (by rwa [pow_one]) hu
  exact unit t (by rw [← jet_fourth hu,hz,mul_zero])

end J2.ThreeEightyNine.Seven
