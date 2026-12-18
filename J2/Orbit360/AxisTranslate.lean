module

public import J2.Orbit360.AxisBounds

/-! # Separating the axis even and odd terms -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial

namespace Quint
variable {K : Type*} [Field K] {p q r u w v f g l h P Q R S T : K[X]}
    {a b c d e t z : K} {n m i j k s : ℕ}

theorem top_ne (hp : p.natDegree = n) (hn : 0 < n) : p.coeff n ≠ 0 := by
  rw [← hp,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hp.symm ▸ hn))

theorem depress [CharZero K] (hp : p.natDegree = 6) :
    ∃ u : K, (p.comp (X+C u)).coeff 5 = 0 := by
  refine ⟨-p.coeff 5 / (6*p.coeff 6),?_⟩
  have hc := top_ne hp (by decide)
  conv_lhs => arg 1; arg 1; rw [p.as_sum_range_C_mul_X_pow,hp]
  norm_num [Finset.sum_range_succ,add_comp,mul_comp,pow_comp,coeff_add,coeff_C_mul,
    coeff_X,coeff_X_add_C_pow,Nat.choose]
  field_simp
  ring

theorem Near.translate (hx : Near p q r) (t : K) :
    Near (p.comp (X+C t)) (q.comp (X+C t)) (r.comp (X+C t)) := by
  induction hx with
  | base =>
    simp only [sub_comp,pow_comp]
    exact .base
  | sub _ hl x ih =>
    simp only [sub_comp,mul_comp,C_comp,pow_comp]
    exact ih.sub hl x

theorem AxisZero.translate (hx : AxisZero p q) (t : K) :
    AxisZero (p.comp (X+C t)) (q.comp (X+C t)) := by
  obtain ⟨R,hR,h₉,L,hL⟩ := hx
  have hr : R.natDegree ≤ 8 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases he : i = 9
    · rwa [he]
    exact (degree_lt_iff_coeff_zero R 10).mp hR _ (by omega)
  have hh : (R.comp (X+C t)).natDegree ≤ 8 := by
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
    exact hr
  exact ⟨_,degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hh.trans_lt (by decide))),
    coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by decide)),L.comp (X+C t),by
      rw [← pow_comp,← sub_comp,hL,mul_comp]⟩

theorem regular_translate (hx : AxisFour.Regular p q) (t : K) :
    AxisFour.Regular (p.comp (X+C t)) (q.comp (X+C t)) := by
  intro a hp hq
  simp [derivative_comp,eval_comp] at hp hq
  exact hx _ hp hq

theorem odd_p (hp : p.natDegree = 6) (h₅ : p.coeff 5 = 0) (h₃ : p.coeff 3 = 0) :
    p.comp (-X) = p-X*C (p.coeff 1)-X*C (p.coeff 1) := by
  conv_lhs => arg 1; rw [p.as_sum_range_C_mul_X_pow,hp]
  conv_rhs => lhs; lhs; rw [p.as_sum_range_C_mul_X_pow,hp]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,add_comp,mul_comp,pow_comp,
    C_comp,X_comp,zero_comp,h₅,h₃,map_zero]
  ring

def oddQuotient (q : K[X]) : K[X] :=
  C (q.coeff 1)+C (q.coeff 3)*X^2+C (q.coeff 5)*X^4

theorem odd_q (hq : q.natDegree = 10) (h₉ : q.coeff 9 = 0) (h₇ : q.coeff 7 = 0) :
    q.comp (-X) = q-X*oddQuotient q-X*oddQuotient q := by
  conv_lhs => arg 1; rw [q.as_sum_range_C_mul_X_pow,hq]
  conv_rhs => lhs; lhs; rw [q.as_sum_range_C_mul_X_pow,hq]
  simp only [oddQuotient,Finset.sum_range_succ,Finset.sum_range_zero,add_comp,mul_comp,pow_comp,
    C_comp,X_comp,zero_comp,h₉,h₇,map_zero]
  ring

theorem quotient_head (q : K[X]) : Head (oddQuotient q) 4 ((oddQuotient q).coeff 4) := by
  refine ⟨natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le ..).trans (by simp))) ((natDegree_C_mul_le ..).trans (by simp)),rfl⟩

end Quint

end J2.Orbit360
