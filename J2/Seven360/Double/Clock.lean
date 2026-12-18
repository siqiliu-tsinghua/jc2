module

public import J2.Seven360.Double.Places
public import J2.GD.Polynomial
public import J2.GD.Local

/-! # The relative position of a second nontrivial cubic orbit -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open GD

variable {u b c : K}

set_option maxHeartbeats 550000 in
theorem second_orbit (hb : b ≠ 0) (hc : c ≠ 0)
    (he : f = C c*(X^3-C a)^8*(X*(X^3-C b))^4)
    (h : Negative 1 8 f A B u) : b = 4*a := by
  let W := X*(X^3-C b)
  have hw : W ≠ 0 := mul_ne_zero X_ne_zero (X_pow_sub_C_ne_zero (by decide) _)
  have hr : W.natDegree = 4 := by
    rw [show W = _ from rfl,natDegree_mul X_ne_zero (X_pow_sub_C_ne_zero (by decide) b),
      natDegree_X,natDegree_X_pow_sub_C]
  have hw' : derivative W = 4*X^3-C b := by
    unfold W
    rw [derivative_mul,derivative_sub,derivative_pow,derivative_X,derivative_C]
    norm_num [map_ofNat]; ring
  have hs (z : K) (hz : W.eval z = 0) : (derivative W).eval z ≠ 0 := by
    simp only [W,eval_mul,eval_X,eval_sub,eval_C,eval_pow] at hz
    rw [hw']
    simp only [eval_sub,eval_mul,eval_ofNat,eval_pow,eval_X,eval_C]
    rcases mul_eq_zero.mp hz with h₁|h₁
    · simp [h₁,hb]
    rw [sub_eq_zero.mp h₁]
    convert mul_ne_zero (show (3:K) ≠ 0 by norm_num) hb using 1
    ring
  have hpart : Parts 8 (f^1) (X^3-C a) (C c*W^4) := by
    have hn := mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero 4 hw)
    refine ⟨by decide,X_pow_sub_C_ne_zero (by decide) _,hn,?_,?_⟩
    · rw [pow_one,he]
      unfold W; ring
    intro z
    rw [rootMultiplicity_mul hn,rootMultiplicity_C,order_pow hw]
    by_cases hz : W.eval z = 0
    · rw [simple_order hz (hs z hz)];decide
    rw [rootMultiplicity_eq_zero hz];decide
  obtain ⟨L,hL⟩ := (polynomial_iff hpart h.pos h.nz h.source).mp ⟨A,B,h⟩
  have hl := op_ne h.source hpart.frac_ne hpart.int_ne hL
  have hd := op_degree h.source hpart.frac_ne hpart.int_ne hL
  rw [natDegree_X_pow_sub_C] at hd
  have ht : 8*W*derivative L+4*derivative W*L = C u*W*(X^3-C a) := by
    apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero 3 hw))
    rw [op,derivative_mul,derivative_C,derivative_pow] at hL
    norm_num [map_ofNat] at hL
    linear_combination hL
  have hdiv : W ∣ L := by
    apply GD.dvd_of_orders hw
    intro z
    by_cases hz : W.eval z = 0
    · rw [simple_order hz (hs z hz)]
      have h₀ := congrArg (eval z) ht
      simp only [eval_add,eval_mul,eval_ofNat,hz,mul_zero,zero_mul,zero_add] at h₀
      have h₁ := (mul_eq_zero.mp h₀).resolve_left
        (mul_ne_zero (by norm_num) (hs z hz))
      exact (GD.root_mem hl).mp (by
        rw [Multiset.mem_toFinset,mem_roots hl];exact h₁)
    rw [rootMultiplicity_eq_zero hz];omega
  obtain ⟨v,hv,hv'⟩ := scalar_dvd hw hl hdiv (by omega)
  rw [hv',derivative_mul,derivative_C] at ht
  have h₂ : 12*C v*derivative W = C u*(X^3-C a) := by
    apply mul_left_cancel₀ hw
    linear_combination ht
  rw [hw'] at h₂
  have h₃ := congrArg (eval 0) h₂
  have h₄ := congrArg (eval 1) h₂
  norm_num at h₃ h₄
  apply mul_left_cancel₀ (mul_ne_zero (show (12 : K) ≠ 0 by norm_num) hv)
  linear_combination (1-a)*h₃-a*h₄

end Double

end J2.Seven360
