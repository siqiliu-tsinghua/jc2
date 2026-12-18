module

public import J2.Split360.Nine.Finish
public import J2.Split360.Nine.Primitive

/-! # Exclusion of the 30 + 30 horizontal profile -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}
variable [CharZero K]

theorem endpoint_test (hj : J ≠ 0) (hd : p.natDegree ≤ 1)
    (h : pair b*derivative q+(-(2*derivative (pair b)))*q= -7*C J*p) :
    p.eval 0+p.eval b=0 := by
  have he : X*(X*derivative q)-C b*(X*derivative q)-4*(X*q)+2*(C b*q) = -7*(C J*p) := by
    rw [pair,derivative_mul,derivative_X,derivative_X_sub_C] at h
    linear_combination h
  have h₀ := congrArg (fun f : K[X] => f.coeff 0) he
  have h₁ := congrArg (fun f : K[X] => f.coeff 1) he
  have h₂ := congrArg (fun f : K[X] => f.coeff 2) he
  simp only [coeff_add,coeff_sub,coeff_neg,neg_mul,coeff_ofNat_mul,coeff_C_mul,coeff_X_mul,
    coeff_X_mul_zero,coeff_derivative,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<2)]
    at h₀ h₁ h₂
  have hx : q.coeff 1=0 := by
    apply mul_left_cancel₀ (by norm_num : (3:K)≠0)
    norm_num at h₂
    linear_combination -h₂
  rw [eq_X_add_C_of_natDegree_le_one hd]
  simp only [eval_add,eval_mul,eval_X,eval_C]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (7:K)≠0) hj)
  norm_num at h₀ h₁
  linear_combination 2*h₀+b*h₁-b^2*hx

theorem Board.impossible [IsAlgClosed K] (h : Board P Q T b u v J) : False := by
  obtain ⟨p,_,hu,ht⟩ := h.regular
  obtain ⟨F,hn⟩ := h.normalized
  obtain ⟨f,U,V,e,w,a,c,hf,hs⟩ := h.sides hn ht
  obtain ⟨L,hl,hd⟩ := hs.linear (k:=3) (by decide)
  have he : term 6 36 (translateY f F) 7=pair b^3*L := hl
  obtain ⟨q,hq⟩ := h.primitive hn he
  exact no_symmetry h ht hu hn hf (hs.finish he (endpoint_test h.chart.jn hd hq))

end J2.Split360.Nine
