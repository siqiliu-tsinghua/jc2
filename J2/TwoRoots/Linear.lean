module

public import J2.TwoRoots.Bracket

/-! # Recovering the last two coefficients from the pole -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {W V T P : Plane K} {d : K} {n : ℕ}

theorem vertical_dy (p : Polynomial K) : pderiv 1 (vertical p) =
    vertical (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq => rw [map_add,map_add,ip,iq,map_add,map_add]
  | monomial i c =>
    simp [← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.derivative_mul,Polynomial.derivative_pow]

namespace TwoRoots
open Polynomial

theorem subY_dx (V : Plane K) (p : Polynomial K) :
    border (pderiv 0 (subY V p)) =
      (derivative p).comp (border V) * border (pderiv 0 V) := by
  rw [subY,pderiv_subst,map_zero,mul_zero,zero_add,vertical_dy,map_mul,← subY,border_subY]

theorem Returns.last (h : Returns 2 T P W V) (hw : border W = 1)
    (hv : border V = Polynomial.X+Polynomial.C d) :
    border P = (coeffX T 2).comp (border V) ∧
    coeffX P 1 = (coeffX T 1).comp (border V) +
      (derivative (coeffX T 2)).comp (border V)*border (pderiv 0 V) := by
  have hc := h.clear (h.bound hw hv) le_rfl
  have he := congrArg border hc
  rw [clearX_border _ _ _ hw] at he
  simp only [Nat.sub_self,pow_zero,one_mul,map_mul,map_pow,hw,one_pow] at he
  refine ⟨he.symm,?_⟩
  norm_num [clearX,Finset.sum_range_succ] at hc
  have hl := congrArg (fun A : Plane K => border (pderiv 0 A)) hc
  simp only [map_add,pderiv_mul,pderiv_pow,map_mul,map_pow,border_x,border_subY,
    hw,zero_mul,subY_dx,he] at hl
  rw [← border_dx]
  norm_num at hl
  linear_combination -hl

theorem Returns.degrees [CharZero K] (h : Returns 2 T P W V) (hw : border W = 1)
    (hv : border V = Polynomial.X+Polynomial.C d)
    (hl : (border (pderiv 0 V)).natDegree ≤ 1)
    (hp : 2 ≤ (border P).natDegree) (hq : (border P).natDegree ≤ n)
    (hr : (coeffX P 1).natDegree ≤ n) :
    2 ≤ (coeffX T 2).natDegree ∧ (coeffX T 1).natDegree ≤ n := by
  obtain ⟨he,hf⟩ := h.last hw hv
  have hm : ∀ p : Polynomial K, (p.comp (border V)).natDegree = p.natDegree := by
    intro p
    rw [hv,natDegree_comp,natDegree_X_add_C,mul_one]
  rw [he,hm] at hp hq
  refine ⟨hp,?_⟩
  rw [← hm,eq_sub_of_add_eq hf.symm]
  apply le_trans (natDegree_sub_le _ _) (max_le hr ?_)
  apply le_trans natDegree_mul_le
  rw [hm,natDegree_derivative]
  omega

end TwoRoots
end J2
