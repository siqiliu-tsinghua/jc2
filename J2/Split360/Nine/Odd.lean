module

public import J2.Split360.Nine.Even

/-! # The forty-five units of order cannot occur on a stationary reverse chart -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial
open scoped Classical

open Pivot Pivot.Point
variable {K E : Type*} [Field K] [Field E] {P Q U V : Plane K} {a b z J : K}
    {f g : K[X]} {m n i j k l : ℕ} {h : Point K E}

variable {d : K[X]}

private theorem separate (hj : J ≠ 0) (he : jac P Q = MvPolynomial.C J*x K^3) :
    h.Separation (h.line 1 P) (fiber h.ι (h.e^1) (drift d P)) 3 := by
  apply Separation.of_eq (neg_ne_zero.mpr hj)
  intro z hz
  refine ⟨_,_,(h.specialize (drift d Q) (by decide : 0 < 1)).le hz,
    (h.specialize (MvPolynomial.pderiv 1 Q) (by decide : 0 < 1)).le hz,?_⟩
  have hv := congrArg (eval z) (congrArg (fiber h.ι (h.e^1)) he)
  rw [drift_jac d,map_sub,map_mul,map_mul,fiber_dy,fiber_dy,eval_sub,eval_mul,eval_mul,
    map_mul,map_pow,fiber_x,fiber_C,eval_mul,eval_C,eval_pow,eval_C,pow_one] at hv
  rw [line,crit,fiber_dy,map_neg,neg_mul,pow_one,← hv]
  ring

private theorem derivative_product (d : K[X]) (hj : J ≠ 0) (he : jac P Q = MvPolynomial.C J*x K^3)
    (h : Point K E) :
    h.weight (h.portion 1 P) (fiber h.ι (h.e^1) (drift d P)) *
      h.total 1 P Q = h.r^(3*(h.portion 1 P).card) := by
  rw [total,weight,weight,← Multiset.prod_map_mul]
  have hv (z : E) (hz : z ∈ h.portion 1 P) :
      h.ν ((fiber h.ι (h.e^1) (drift d P)).eval z) *
        h.ν ((h.line 1 Q).eval z) = h.r^3 := by
    have hu := isRoot_of_mem_roots (Multiset.mem_of_le (h.portion_le 1 P) hz)
    change (derivative (fiber h.ι (h.e^1) P)).eval z=0 at hu
    have ht := congrArg (eval z) (congrArg (fiber h.ι (h.e^1)) he)
    rw [drift_jac d,map_sub,map_mul,map_mul,fiber_dy,fiber_dy,eval_sub,eval_mul,eval_mul,hu,
      zero_mul,sub_zero,map_mul,map_pow,fiber_x,fiber_C,eval_mul,eval_C,eval_pow,eval_C] at ht
    rw [line,crit,← map_mul,ht,map_mul,h.constant hj,one_mul,map_pow,pow_one]
  rw [Multiset.map_congr rfl hv,Multiset.map_const',Multiset.prod_replicate,pow_mul]

private theorem reduced (hj : J ≠ 0) (he : jac P Q = MvPolynomial.C J*x K^3)
    (hp : border (drift d P) = 0) (hq : border (drift d Q) = 0) (h : Point K E) :
    h.Separation (h.line 1 P) (h.line 1 Q) 2 := by
  obtain ⟨A,ha⟩ := x_dvd hp
  obtain ⟨B,hb⟩ := x_dvd hq
  have hh : A*MvPolynomial.pderiv 1 Q-MvPolynomial.pderiv 1 P*B = MvPolynomial.C J*x K^2 := by
    apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (0:Fin 2) : x K ≠ 0)
    rw [drift_jac d,ha,hb] at he
    linear_combination he
  apply Separation.of_eq (neg_ne_zero.mpr hj)
  intro z hz
  refine ⟨_,_,(h.specialize B (by decide : 0 < 1)).le hz,
    (h.specialize A (by decide : 0 < 1)).le hz,?_⟩
  have hv := congrArg (eval z) (congrArg (fiber h.ι (h.e^1)) hh)
  rw [map_sub,map_mul,map_mul,fiber_dy,fiber_dy,eval_sub,eval_mul,eval_mul,
    map_mul,map_pow,fiber_x,fiber_C,eval_mul,eval_C,eval_pow,eval_C,pow_one] at hv
  rw [line,crit,line,crit,map_neg,neg_mul,pow_one,← hv]
  ring

theorem odd [CharZero K] [IsAlgClosed K] [IsAlgClosed E]
    (hj : J ≠ 0) (he : jac P Q = MvPolynomial.C J*x K^3)
    (dp : (border P).natDegree = 36) (dq : (border Q).natDegree = 60)
    (hd : (border (drift d P)).natDegree ≤ 18) (ho : h.total 1 P Q=h.r^45) : False := by
  have ep := base_nz dp (by decide)
  have eq := base_nz dq (by decide)
  have hp : border (drift d P) = 0 := by
    by_contra hn
    have ht := h.specialize (drift d P) (by decide : 0 < 1)
    have hh := lower (h.line_lift P (by decide : 0 < 1)) ht ep hn
      (separate hj he) (fun a => min_le_right _ ((border (drift d P)).rootMultiplicity a))
    have hu := derivative_product d hj he h
    rw [ho,h.portion_card (by decide) ep,base_degree dp,portion] at hu
    have hv := mul_le_mul_left hh (h.r^45)
    rw [← pow_add,hu,pow_le_pow_iff_right_of_lt_one₀ h.rp h.small] at hv
    omega
  have hq : border (drift d Q) = 0 := by
    have hs := congrArg border he
    rw [drift_jac d,map_sub,map_mul,map_mul,border_dy,border_dy,hp,zero_mul,zero_sub,
      map_mul,map_pow,border_x,zero_pow (by decide),mul_zero,neg_eq_zero,mul_eq_zero] at hs
    exact hs.resolve_left ep
  obtain ⟨n,hn⟩ := even_total hp hq ep eq (reduced hj he hp hq h)
  have hu := (pow_le_pow_iff_right_of_lt_one₀ h.rp h.small).mp ((ho.symm.trans hn).le)
  have hv := (pow_le_pow_iff_right_of_lt_one₀ h.rp h.small).mp ((hn.symm.trans ho).le)
  omega

end J2.Split360.Nine
