module

public import J2.Eightfold.MotherRows
public import J2.GD.Positive.Theta
public import J2.Univariate.ClockRoots

/-! # The cubic clock with three cancelling eightfold contributions -/

@[expose] public section
noncomputable section
namespace J2.TripleClock
open Polynomial Eightfold Eightfold.Mother

variable {K : Type*} [Field K] {F L R V H S T : K[X]} {a b c d e z w u k l j : K}
    {i n m : ℕ}

def cubic (z w : K) : K[X] := X*(X-C z)*(X-C w)

theorem cubic_monic (z w : K) : (cubic z w).Monic :=
  (monic_X.mul (monic_X_sub_C _)).mul (monic_X_sub_C _)

theorem cubic_degree (z w : K) : (cubic z w).natDegree = 3 := by
  rw [cubic,(monic_X.mul (monic_X_sub_C z)).natDegree_mul (monic_X_sub_C w),
    monic_X.natDegree_mul (monic_X_sub_C z),natDegree_X,natDegree_X_sub_C,natDegree_X_sub_C]

def aux (F V : K[X]) := 13*derivative F*V-F*derivative V

def label (k : K) : Prop := k^2-20*k+343 = 0

/-- Two equal terminal labels at z,w. The third root is placed at zero. -/
structure Match (z w k l : K) (L : K[X]) : Prop where
  first : label k
  other : label l
  pair : k*(z*(z-w))^3*(L.eval z)^2 = k*(w*(w-z))^3*(L.eval w)^2
  third : k*(w*(w-z))^3*(L.eval w)^2 = l*(z*w)^3*(L.eval 0)^2

structure Model (z w k l : K) (L R V : K[X]) : Prop where
  angles : Match z w k l L
  lm : L.Monic
  ld : L.natDegree = 3
  rm : R.Monic
  rd : R.natDegree = 12
  vm : V.Monic
  vd : V.natDegree = 22
  clock : ∃ a : K, clockOp (cubic z w) L R = C a
  equation : aux (cubic z w) V = 17*R^2

/-- The auxiliary equation is the derivative identity for the degree-22
difference obtained by cancelling the leading terms of LR³ and F¹³. -/
theorem auxiliary [CharZero K] (hf : F.Monic) (df : F.natDegree = 3)
    (hl : L.Monic) (dl : L.natDegree = 3) (hr : R.Monic) (dr : R.natDegree = 12)
    (hd : d ≠ 0) (he : clockOp F L R = C d) :
    ∃ V, V.Monic ∧ V.natDegree = 22 ∧ aux F V = 17*R^2 := by
  have hn := (hl.mul (hr.pow 3)).ne_zero
  have hdeg : (L*R^3).natDegree = 39 := by
    rw [hl.natDegree_mul (hr.pow 3),natDegree_pow,dr,dl]
  obtain ⟨b,hb⟩ := lower_natDegree (hf.pow 13).ne_zero hn (by rw [hdeg,natDegree_pow,df])
    (by omega)
  let W := L*R^3-C b*F^13
  have hw : aux F W = C d*R^2 := by
    unfold W aux
    rw [map_sub,derivative_mul,derivative_mul,derivative_C,derivative_pow,
      derivative_pow]
    norm_num [map_ofNat]
    unfold clockOp at he
    linear_combination R^2*he
  have hw' : W ≠ 0 := by
    intro hz
    exact mul_ne_zero (C_ne_zero.mpr hd) (pow_ne_zero 2 hr.ne_zero)
      (by rw [← hw,hz]; simp [aux])
  have ht : GD.theta 13 1 F W = X*(C d*R^2) := by
    rw [GD.theta_eq,← hw,aux]; push_cast; ring
  have hlt : W.natDegree < 39 := hb.trans_eq hdeg
  have hθ := (GD.theta_degree (m := 13) (n := 1) hf.ne_zero hw' (by omega)).2
  have hu : (C d*R^2).natDegree = 24 := by
    rw [natDegree_C_mul hd,natDegree_pow,dr]
  rw [ht,natDegree_X_mul (mul_ne_zero (C_ne_zero.mpr hd) (pow_ne_zero _ hr.ne_zero)),hu,df] at hθ
  have dw : W.natDegree = 22 := by omega
  have hd' : 17*W.leadingCoeff = d := by
    have hv := congrArg (fun p : K[X] => p.coeff (F.natDegree+W.natDegree)) ht
    rw [GD.theta_top,df,dw,show 3+22 = 24+1 by decide,coeff_X_mul,coeff_C_mul,
      ← show (R^2).natDegree = 24 by rw [natDegree_pow,dr],coeff_natDegree,
      (hr.pow 2).leadingCoeff,hf.leadingCoeff] at hv
    norm_num at hv
    exact hv
  have hlc := leadingCoeff_ne_zero.mpr hw'
  refine ⟨W*C W.leadingCoeff⁻¹,monic_mul_leadingCoeff_inv hw',
    by rw [natDegree_mul_C (inv_ne_zero hlc),dw],?_⟩
  rw [← hd',map_mul,map_ofNat] at hw
  have eq : C W.leadingCoeff * C W.leadingCoeff⁻¹ = 1 := by
    rw [← map_mul,mul_inv_cancel₀ hlc,map_one]
  unfold aux at *
  rw [derivative_mul,derivative_C]
  linear_combination C W.leadingCoeff⁻¹*hw + 17*R^2*eq

end J2.TripleClock
