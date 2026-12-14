module

public import J2.Seventeen.Mixed

/-! # The Hankel determinant of the seventh through ninth coefficients -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Good GD

variable {K E : Type*} [Field K] [Field E] {f g l A B s : K[X]}

def NextHankel (s : Polynomial K) : Prop :=
  s.coeff 7*s.coeff 9 ≠ (s.coeff 8)^2

set_option maxHeartbeats 700000 in
theorem Quartics.next_hankel [CharP K 7] [IsAlgClosed K] (q : Quartics f g l A B)
    (h₀ : s.coeff 0 = 1) (h : Agree 10 (s^2) f) : NextHankel s := by
  have hm := q.units h₀ (h.lower (by decide))
  obtain ⟨T,a,t⟩ := q.split
  by_cases ha : a = 0
  · subst a
    obtain ⟨x,y,_,rfl,_⟩ := square_normal q t
    have hz := (square_rows h₀ (h.lower (by decide))).2.1
    have hn : s.coeff 8 ≠ 0 := fun he => hm.hankel (by simp [he,hz])
    unfold NextHankel
    rw [hz,zero_mul]
    exact (pow_ne_zero 2 hn).symm
  obtain ⟨b,rfl,hb⟩ := triple_normal q t ha
  obtain ⟨_,e₇,e₈,hs⟩ := triple_coeffs h₀ (h.lower (by decide))
  have e₉ := hs h
  unfold NextHankel
  rw [e₇,e₈,e₉]
  have hn := pow_ne_zero 16 ha
  clear * - hb hn
  rcases hb with rfl|hb
  · grind
  have he : (-2*a^7+2*b^7)*(-3*a^9-a^8*b+2*a^7*b^2+3*a^2*b^7+a*b^8-2*b^9)
      - (2*a^7*b-2*b^8)^2 = -2*a^16 := by grind
  exact sub_ne_zero.mp (he.trans_ne (mul_ne_zero (by grind) hn))

theorem lift_hankel {R : ValuationSubring K} (φ : R →+* E) {S : Polynomial R}
    {a : K} (hs : S.map R.subtype = Good.dilate a s)
    (h : NextHankel (S.map φ)) : NextHankel s := by
  intro he
  have hw : S.coeff 7*S.coeff 9 = (S.coeff 8)^2 := by
    apply R.subtype_injective
    simp only [map_mul,map_pow,← coeff_map,hs,coeff_dilate]
    linear_combination a^16*he
  apply h
  simpa only [map_mul,map_pow,coeff_map] using congrArg φ hw

end J2.Seventeen
