module

public import J2.ThreeEightyFour.QuinticCharts
public import J2.ThreeEightyFour.QuinticZero
public import J2.ThreeEightyFour.QuinticInput

/-! # Every leading root has zero linear and quadratic coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K]
variable {a b X w : K}

theorem HomogeneousRows.impossible (s : HomogeneousRows a b X w) : False := by
  have hb := s.third
  have hw : w ≠ 0 := by
    rintro rfl
    have he := s.ratio
    norm_num [hb] at he
  by_cases ht : X+a = 0
  · have he : X = -a := eq_neg_of_add_eq_zero_left ht
    subst X
    exact s.first
  have hs := (mul_eq_zero.mp s.eq4).resolve_left ht
  have hx : X ≠ 0 := by
    rintro rfl
    simp only [zero_add] at ht
    simp [hb,hw,ht] at hs
  let q := a*w/X
  have ha : a = q*X/w := by dsimp [q]; field_simp
  have hl : q + w ≠ 0 := by
    have hh : q+w = (X+a)*w/X := by dsimp [q]; field_simp; ring
    rw [hh]
    exact div_ne_zero (mul_ne_zero ht hw) hx
  have hd : b = 5*(1-q^2)*X^2/(2*w*(q+w)) := by
    apply (eq_div_iff (show 2*w*(q+w) ≠ 0 by simp [hw,hl])).mpr
    dsimp [q]
    field_simp
    linear_combination -hs
  have hn : q^2-1 ≠ 0 := by
    intro he
    apply hb
    rw [hd,sub_eq_zero.mp he,sub_self,mul_zero,zero_mul,zero_div]
  exact HomogeneousRows.second (by rw [← ha,← hd]; exact s) hw hx hl hn

theorem Rows.no_first {d e h k : K} (s : Rows 1 a b X d e h k) : False := by
  obtain ⟨_,_,_,_,ht⟩ := s.reduce
  exact ht.homogeneous.impossible

end J2.ThreeEightyFour.Quintic
