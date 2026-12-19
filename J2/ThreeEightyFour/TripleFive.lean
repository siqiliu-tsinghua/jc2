module

public import J2.ThreeEightyFour.TripleSystem

/-! # A constant remainder eliminates five triple points -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial GD.Triples

variable {K : Type*} [Field K] [CharZero K]
    {A H L T R : K[X]} {c α : K} {n : ℕ}

omit [CharZero K] in
theorem monic_scalar (h : T.Monic) (hd : T.natDegree = 0) : T = 1 := by
  have ht := h.leadingCoeff
  rw [leadingCoeff,hd] at ht
  rw [eq_C_of_natDegree_eq_zero hd,ht,map_one]

theorem System.five (h : System 5 A H L T R c α) : False := by
  have ht := monic_scalar h.mt (by have := h.td;omega)
  have hr := eq_C_of_natDegree_eq_zero (show R.natDegree = 0 by have := h.rd;omega)
  let r := R.coeff 0
  have hs : H = C α*L+A*C r := by
    have he := h.split
    rw [ht,one_pow,mul_one] at he
    exact he.trans (by rw [← show R = C r from hr])
  let U := 5*C α*L+4*A*C r
  have he : U*(derivative A*L-A*derivative L) = C c := by
    have hm := h.clock
    rw [Relation,hs,derivative_add,derivative_C_mul,derivative_mul,derivative_C] at hm
    unfold U
    linear_combination hm
  have hu : U.natDegree = 0 := by
    have hv := natDegree_le_of_dvd (show U ∣ C c from ⟨_,he.symm⟩) (C_ne_zero.mpr h.cn)
    rw [natDegree_C] at hv
    omega
  have hd : 5*C α*derivative L+4*derivative A*C r = 0 := by
    have hv := derivative_eq_zero.mpr hu
    unfold U at hv
    rw [derivative_add,derivative_mul,derivative_mul,derivative_mul,
      derivative_mul,derivative_C,derivative_C] at hv
    norm_num at hv
    linear_combination hv
  have hm : derivative A ∣ C (5*α*c) := by
    refine ⟨U^2,?_⟩
    rw [map_mul,map_mul,map_ofNat]
    linear_combination -5*C α*he-A*U*hd
  have hb := natDegree_le_of_dvd hm (C_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) h.an) h.cn))
  rw [natDegree_C,natDegree_derivative,h.da] at hb
  contradiction

end J2.ThreeEightyFour.TripleColumn
