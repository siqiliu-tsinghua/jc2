module

public import J2.ThreeNinetyOne.Eleven.MixedHigh
public import J2.ThreeNinetyOne.Eleven.MixedResidues

/-! # Excluding the mixed forty-nine case -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}

variable [CharP K 7]

theorem high_unit (ht : t.coeff 0 = 1) : Agree 49 (t^49) 1 := by
  have hv := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (show (t-1).coeff 0 = 0 by
    rw [coeff_sub,ht,coeff_one_zero,sub_self])) (7^2)
  rw [sub_pow_char_pow _ _ 2 (p:=7),one_pow] at hv
  exact hv

theorem Direction.form (x : Direction h u v z) (he : Agree 49 (h^4) f)
    (ht : t.coeff 0 = 1) (hf : f^37 = g*t^49) : Direction g u v z := by
  have hh : Agree 49 (f^37) h := by
    apply (he.symm.pow 37).trans
    rw [show (h^4)^37 = h*(h^3)^49 by ring]
    simpa only [mul_one] using (Agree.refl h).mul (high_unit (unit_origin_pow x.unit 3))
  have hg : Agree 49 (f^37) g := by
    rw [hf]
    simpa only [mul_one] using (Agree.refl g).mul (high_unit ht)
  exact x.replace (hg.symm.trans hh)

theorem Mixed.no_contact (ha : a ≠ 0) (hb : b ≠ 0) (hn : a ≠ b)
    (hf : f = L a^13*L b^3*L c^4) (hg : g = L a^4*L b^16*L c^5)
    (h : Model f g l) : b ≠ c := by
  rintro rfl
  have he := high_zero h ha hb hb hn hf hg
  have hz : (7:K) = 0 := CharP.cast_eq_zero K 7
  apply pow_ne_zero 7 hb
  unfold high at he
  linear_combination he-(5*a^4*b^3+20*a^3*b^4+18*a^2*b^5+4*a*b^6)*hz

theorem Model.no_mixed (m : Model f g l) (he : Agree 49 (h^4) f) (x : Direction h u v z)
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : a ≠ b) (ht : t.coeff 0 = 1) (dt : t.natDegree ≤ 1)
    (hf : f = L a^13*L b^3*t^4) (hg : g = L a^4*L b^16*t^5) : False := by
  have hi : t = L (t.coeff 1) := by
    simpa [Finset.sum_range_succ,ht,linear] using
      t.as_sum_range_C_mul_X_pow' (show t.natDegree < 2 by omega)
  have hy : Direction (Mixed.form a b (t.coeff 1)) u v z := by
    apply x.form he (unit_origin_mul (unit_origin_mul (unit_origin_pow (linear_zero a) 9)
      (unit_origin_pow (linear_zero b) 2)) (unit_origin_pow ht 3))
    unfold Mixed.form
    rw [hf,← hi]
    ring
  rw [hi] at hf hg
  have hc := Mixed.no_contact ha hb hn hf hg m
  obtain ⟨ht',hp,hq⟩ := Mixed.residues ha hb hn hc hy
  exact Mixed.exclude hb (Mixed.high_zero m ha hb ht' hn hf hg) hp hq

end J2.ThreeNinetyOne.Eleven
