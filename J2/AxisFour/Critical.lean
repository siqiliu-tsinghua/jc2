module

public import J2.AxisFour.Cubic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # A common critical point on the axis of mass two or four -/

@[expose] public section
noncomputable section
namespace J2.AxisFour
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {p q T r A B D w : K[X]} {c : K} {k : ℕ}

theorem Reduction.constant (h : Reduction p q T r A B c k) (hk : k = 2 ∨ k = 4) :
    A = 0 ∧ r.natDegree = 0 := by
  have hw := h.vanishing rfl hk
  have hb : B.natDegree = 0 := by
    have hd : (3*B).natDegree ≤ 0 := by
      rw [show 3*B = -(4*C c) by linear_combination hw]
      compute_degree
    rw [← map_ofNat C (n := 3),natDegree_C_mul (by norm_num : (3:K) ≠ 0)] at hd
    omega
  have hr := h.estimate rfl hk
  rw [hw,mul_zero,sub_zero,natDegree_pow] at hr
  have hd := h.minor
  have ht := h.major
  have ha : A = 0 := by
    by_contra hn
    have hh := natDegree_sub_le (r^2) B
    rw [show r^2-B = T*A by linear_combination h.square,
      natDegree_mul (ne_zero_of_natDegree_gt (show 0 < T.natDegree by omega)) hn,
      natDegree_pow] at hh
    omega
  have hs := congrArg natDegree h.square
  rw [natDegree_pow,ha,mul_zero,zero_add,hb] at hs
  exact ⟨ha,by omega⟩

variable [IsAlgClosed K]

theorem Reduction.critical (h : Reduction p q T r A B c k) (hk : k = 2 ∨ k = 4) :
    ∃ z, (derivative p).eval z = 0 ∧ (derivative q).eval z = 0 := by
  obtain ⟨ha,hr⟩ := h.constant hk
  have hh : (derivative T).natDegree ≠ 0 := by rw [natDegree_derivative,h.major]; omega
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (derivative T) (degree_ne_of_natDegree_ne hh)
  rw [IsRoot] at hz
  have he := congrArg (fun f : K[X] => (derivative f).eval z) h.second
  norm_num [ha,derivative_mul,derivative_pow,derivative_eq_zero.mpr hr,hz,map_ofNat] at he
  refine ⟨z,?_,he⟩
  rw [h.first]
  norm_num [derivative_pow,hz,derivative_eq_zero.mpr hr]

theorem critical (hp : p.natDegree = 2*k) (hq : q.natDegree = 3*k)
    (hk : k = 2 ∨ k = 4) (hc : (q^2-p^3-C c*p).natDegree ≤ k) :
    ∃ z, (derivative p).eval z = 0 ∧ (derivative q).eval z = 0 := by
  obtain ⟨T,r,A,B,h|h⟩ := reduce hp hq (by omega) hc
  · exact h.critical hk
  simpa using h.critical hk

end J2.AxisFour
