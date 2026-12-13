module

public import J2.GD.Positive.Theta
public import J2.Univariate.RootPower

/-! # A degree estimate for a rational logarithmic derivative -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {U V h G : Polynomial K} {c a : K} {d : ℕ}

/-- The equation h (log(U/V))' = c, written without fractions. -/
structure LogRatio (h U V : Polynomial K) (c : K) : Prop where
  left : U ≠ 0
  right : V ≠ 0
  source : c ≠ 0
  eqn : h*(V*derivative U-U*derivative V) = C c*(U*V)

namespace LogRatio

theorem cancel (e : LogRatio h (G*U) (G*V) c) : LogRatio h U V c := by
  refine ⟨right_ne_zero_of_mul e.left,right_ne_zero_of_mul e.right,e.source,?_⟩
  have he := e.eqn
  rw [derivative_mul,derivative_mul] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 (left_ne_zero_of_mul e.left))
  linear_combination he

theorem reduce (e : LogRatio h U V c) :
    ∃ M N G : Polynomial K, U = G*M ∧ V = G*N ∧ IsRelPrime M N ∧ LogRatio h M N c := by
  obtain ⟨M,N,G,hr,rfl,rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors U e.left V
  exact ⟨M,N,G,rfl,rfl,hr,e.cancel⟩

variable [CharZero K]

theorem extract (e : LogRatio h (C a*U^d) (V^d) c) (hd : 0 < d) :
    LogRatio h U V (c/d) := by
  have hu : U ≠ 0 := fun hz => e.left (by rw [hz,zero_pow hd.ne',mul_zero])
  have hv : V ≠ 0 := fun hz => e.right (by rw [hz,zero_pow hd.ne'])
  have hd' : (d:K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hh : (d:Polynomial K)*C (c/d) = C c := by
    rw [← C_eq_natCast,← map_mul,mul_div_cancel₀ _ hd']
  have he := e.eqn
  rw [derivative_mul,derivative_C,zero_mul,zero_add] at he
  refine ⟨hu,hv,div_ne_zero e.source hd',?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero e.left e.right)
    (Nat.cast_ne_zero (R := Polynomial K) |>.mpr hd.ne'))
  linear_combination U*V*he - C a*h*V^d*V*scaled_derivative_pow U d +
    C a*h*U^d*U*scaled_derivative_pow V d - C a*U^d*V^d*U*V*hh

theorem radial_lower (hu : U ≠ 0) (hv : V ≠ 0) (hl : U.natDegree < V.natDegree) :
    V.natDegree ≤ (V*radial U-U*radial V).natDegree := by
  have hc : (V*radial U-U*radial V).coeff (V.natDegree+U.natDegree) ≠ 0 := by
    rw [coeff_sub,coeff_mul_add_eq_of_natDegree_le le_rfl (radial_le U),add_comm,
      coeff_mul_add_eq_of_natDegree_le le_rfl (radial_le V),radial_coeff,radial_coeff]
    rw [show V.coeff V.natDegree*((U.natDegree:K)*U.coeff U.natDegree) -
        U.coeff U.natDegree*((V.natDegree:K)*V.coeff V.natDegree) =
        ((U.natDegree:K)-V.natDegree)*U.leadingCoeff*V.leadingCoeff by
          simp only [coeff_natDegree]; ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hl.ne))
      (leadingCoeff_ne_zero.mpr hu)) (leadingCoeff_ne_zero.mpr hv)
  exact (Nat.le_add_right _ _).trans (le_natDegree_of_ne_zero hc)

theorem size (e : LogRatio h U V c) (he : U.natDegree = V.natDegree) :
    h.natDegree ≤ U.natDegree+1 := by
  let b := U.leadingCoeff/V.leadingCoeff
  let W := U-C b*V
  have hh : h*(V*radial W-W*radial V) = C c*(X*(U*V)) := by
    simp only [W,radial,derivative_sub,derivative_mul,derivative_C]
    linear_combination X*e.eqn
  have hn : h*(V*radial W-W*radial V) ≠ 0 := by
    rw [hh]
    exact mul_ne_zero (C_ne_zero.mpr e.source) (mul_ne_zero X_ne_zero (mul_ne_zero e.left e.right))
  have hw : W ≠ 0 := fun hw => hn (by simp [hw,radial])
  have hl : W.natDegree < V.natDegree := by
    have hle : W.natDegree ≤ V.natDegree :=
      (natDegree_sub_le _ _).trans (max_le he.le (natDegree_C_mul_le _ _))
    apply hle.lt_of_ne
    intro he'
    apply leadingCoeff_ne_zero.mpr hw
    rw [← coeff_natDegree,he',show W = _ from rfl,coeff_sub,coeff_C_mul,
      ← he,coeff_natDegree,he,coeff_natDegree]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr e.right)).symm
  have hlow := radial_lower hw e.right hl
  have hd := congrArg natDegree hh
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      natDegree_C_mul e.source,natDegree_X_mul (mul_ne_zero e.left e.right),
      natDegree_mul e.left e.right] at hd
  omega

end LogRatio
end J2.GD
