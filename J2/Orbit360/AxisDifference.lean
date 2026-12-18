module

public import J2.Orbit360.AxisJet

/-! # The two highest surviving odd and even terms -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial

namespace Quint
variable {K : Type*} [Field K] {p q r u w v f g l h P Q R S T : K[X]}
    {a b c d e t z : K} {n m i j k s : ℕ}

variable [CharZero K]

omit [CharZero K] in
theorem halves (hr : r.natDegree ≤ 14) :
    (r.comp (-X)).natDegree ≤ 14 := by
  rw [natDegree_comp,natDegree_neg,natDegree_X,mul_one]
  exact hr

theorem even (hu : Head u 6 a) (hw : Head w 10 b) (hv : Head v 4 t)
    (hl : l.natDegree ≤ 18) (hr : r.natDegree ≤ 14)
    (he : (w+X*v)^3-(u+X*C d)^5-r = f+g+l+h)
    (ho : (w-X*v)^3-(u-X*C d)^5-r.comp (-X) = f-g+l-h) :
    Head (w^3-u^5-f) 20 (10*a^3*d^2-3*b*t^2) := by
  have hh : (w^3-u^5-f-X^2*(10*u^3*C d^2-3*w*v^2)).natDegree ≤ 19 := by
    refine (Cap.half (n := 19) (i := 0) (Cap.low ?_)).degree le_rfl
    have he' : 2*(w^3-u^5-f-X^2*(10*u^3*C d^2-3*w*v^2)) =
        r+r.comp (-X)+2*l+10*X^4*u*C d^4 := by
      linear_combination he + ho
    rw [he']
    have hm := natDegree_add_le_of_degree_le hr (halves hr)
    have hj := (natDegree_mul_le (p := (2:K[X])) (q := l)).trans (show
      (2:K[X]).natDegree+l.natDegree ≤ 18 by simp [hl])
    have ht : (10*X^4*u*C d^4).natDegree ≤ 10 := by
      have hh := ((Head.variable_head.pow 4).mul hu).mul ((Head.const d).pow 4)
      have he'' := (hh.scale (10:K)).bound
      simpa [mul_assoc,map_ofNat] using he''
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (by omega) (by omega))
      (by omega)
  have hT := (Head.variable_head (K := K)).pow 2
  have h₁ := ((hu.pow 3).mul ((Head.const d).pow 2)).scale 10
  have h₂ := (hw.mul (hv.pow 2)).scale 3
  have h₃ := (Head.lower (n := 20) (Nat.lt_succ_of_le hh)).add (hT.mul (h₁.sub h₂))
  simpa [mul_assoc,map_ofNat] using h₃

theorem odd (hu : Head u 6 a) (hv : Head v 4 t)
    (hh : h.natDegree ≤ 13) (hr : r.natDegree ≤ 14)
    (he : (w+X*v)^3-(u+X*C d)^5-r = f+g+l+h)
    (ho : (w-X*v)^3-(u-X*C d)^5-r.comp (-X) = f-g+l-h) :
    Head (X*(3*w^2*v-5*u^4*C d)-g) 15 (10*a^2*d^3-t^3) := by
  have hl : (X*(3*w^2*v-5*u^4*C d)-g-X^3*(10*u^2*C d^3-v^3)).natDegree ≤ 14 := by
    refine (Cap.half (n := 14) (i := 0) (Cap.low ?_)).degree le_rfl
    rw [show 2*(X*(3*w^2*v-5*u^4*C d)-g-X^3*(10*u^2*C d^3-v^3)) =
        r-r.comp (-X)+2*h+2*X^5*C d^5 by linear_combination he-ho]
    have hm := (natDegree_sub_le ..).trans (max_le hr (halves hr))
    have hj : (2*h).natDegree ≤ 14 :=
      natDegree_mul_le.trans (by simp; omega)
    have ht : (2*X^5*C d^5).natDegree ≤ 14 := by
      have he' := (((Head.variable_head.pow 5).mul ((Head.const d).pow 5)).scale (2:K)).bound
      apply le_trans _ (by decide : 5 ≤ 14)
      simpa [mul_assoc,map_ofNat] using he'
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le hm hj) ht
  have h₁ := ((hu.pow 2).mul ((Head.const d).pow 3)).scale 10
  have h₂ := (Head.variable_head.pow 3).mul (h₁.sub (hv.pow 3))
  have h₃ := (Head.lower (n := 15) (Nat.lt_succ_of_le hl)).add h₂
  simpa [mul_assoc,map_ofNat] using h₃

end Quint

end J2.Orbit360
