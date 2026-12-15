module

public import J2.GD.Jet.FreeOrbit
public import J2.Good.Balance
public import J2.HundredEight.FourTerminal

/-! # Auxiliary cubic for the positions of eight three-element orbits -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {f g l : Polynomial K} {x y z u : K}

/-- A jet of order thirteen with relatively prime degree bounds determines
a cubic auxiliary polynomial from the difference of the two powers. -/
structure System (f g l : Polynomial K) : Prop where
  jet : Jet 2 3 13 f g
  df : f.natDegree = 8
  dg : g.natDegree = 5
  low : l.natDegree ≤ 3
  data : Good.Balance 2 3 13 f g l

theorem system (h : Jet 2 3 13 f g) (hf : f.natDegree = 8) (hg : g.natDegree ≤ 5) :
    ∃ l, System f g l := by
  have hn : f ≠ 0 := fun he => by rw [he,natDegree_zero] at hf; omega
  have hm : g ≠ 0 := fun he => by simpa [he] using h.value
  obtain ⟨he,hd⟩ := theta_degree hn hm (show 2*f.natDegree ≠ 3*g.natDegree by omega)
  obtain ⟨N,hN⟩ := h.theta_eq
  have hh : N ≠ 0 := right_ne_zero_of_mul (hN ▸ he)
  rw [hN,natDegree_mul (pow_ne_zero _ X_ne_zero) hh,natDegree_X_pow] at hd
  have hv : theta 2 3 f g = C (N.coeff 0)*X^13 := by
    rw [hN,mul_comm,← eq_C_of_natDegree_eq_zero (show N.natDegree = 0 by omega)]
  have hx : N.coeff 0 ≠ 0 := fun h₀ => he (by rw [hv,h₀,map_zero,zero_mul])
  obtain ⟨l,hl,hl'⟩ := Good.balance (by decide) (by decide) (by decide)
    (by rw [coeff_zero_eq_eval_zero,h.base]) (by rw [coeff_zero_eq_eval_zero,h.value]) hx hv
  exact ⟨l,h,hf,by omega,by omega,hl⟩

namespace System

omit [CharZero K] in
theorem row (h : System f g l) (i : ℕ) :
    13*((g*l).coeff i)-(3*((GD.radial g*l).coeff i)-(g*GD.radial l).coeff i) =
      13*f.coeff i := by
  have he := congrArg (fun P : Polynomial K => P.coeff i) h.data.second
  rw [coeff_sub,Good.bracket_eq,theta_coeff,coeff_natCast_mul,coeff_natCast_mul] at he
  norm_num at he
  exact he

theorem top (h : System f g l) : l.coeff 3 ≠ 0 := by
  have hl (j : ℕ) (hj : 3 < j) : l.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (h.low.trans_lt hj)
  have hg (j : ℕ) (hj : 5 < j) : g.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (h.dg.trans_lt hj)
  have hn : f.coeff 8 ≠ 0 := by
    rw [← h.df,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun hz => by simpa [hz] using h.df)
  intro he
  have ht := h.row 8
  norm_num [coeff_product,Finset.sum_range_succ,radial_coeff,hl,hg,he,hn] at ht

end System

end J2.EightCycles
