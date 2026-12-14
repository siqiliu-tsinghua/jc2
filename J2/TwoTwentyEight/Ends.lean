module

public import J2.TwoTwentyEight.Mother
public import J2.GD.Flux.Transport

/-! # Orders and leading coefficients at the two distinguished points -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K} {Z : Plane K} {ε : K} {i k l : ℕ}

def EndPoint (z ε : K) := z = 0 ∧ ε = -1 ∨ z = 1 ∧ ε = 1

def den (K : Type*) [Field K] : Plane K := vertical (span K^7)

section
omit [CharZero K] [IsAlgClosed K]

theorem EndPoint.seven (h : EndPoint z ε) : ε^7 = ε := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num

theorem EndPoint.six (h : EndPoint z ε) : ε^6 = 1 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num

theorem EndPoint.sq (h : EndPoint z ε) : ε*ε = 1 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num

theorem EndPoint.shift (h : EndPoint z ε) :
    (span K).comp (X+C z) = X*(X+C ε) := by
  rw [span,mul_comp,sub_comp,X_comp,one_comp]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [map_neg,map_one,map_zero] <;> ring

theorem EndPoint.order (h : EndPoint z ε) (d : Sevens P Q f J) :
    f.rootMultiplicity z = 7 := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact d.leftRoot
  exact d.rightRoot

theorem EndPoint.lead (h : EndPoint z ε) (hm : Mother f M) (hd : border P = f^k) :
    entry (center z P) 0 (7*k) = (ε*M.eval z)^k := by
  rw [entry,← border_coeff,border_center,hd,hm.factor,pow_comp,mul_comp,pow_comp,h.shift,
    mul_pow X (X+C ε) 7,mul_assoc,mul_pow,← pow_mul]
  have hy (g : Polynomial K) (n : ℕ) : (X^n*g).coeff n = g.eval 0 := by
    rw [← coeff_zero_eq_eval_zero]
    simpa only [zero_add] using coeff_X_pow_mul g n 0
  rw [hy,eval_pow,eval_mul,eval_pow,eval_add,eval_X,eval_C,zero_add,h.seven,
    eval_comp,eval_add,eval_X,eval_C,zero_add]

theorem EndPoint.denominator (h : EndPoint z ε) :
    center z (den K) = vertical (X^7*(X+C ε)^7) := by
  rw [den,center_vertical,pow_comp,h.shift,mul_pow]

theorem EndPoint.weight (h : EndPoint z ε) :
    Bound (inward 1 2) (center z (den K)) (-7) := by
  rw [h.denominator,map_mul,map_pow,map_pow,vertical_X,map_add,vertical_X,vertical_C]
  have hl : Bound (inward 1 2) (y K+MvPolynomial.C ε) 0 :=
    ((bound_y K _).mono (by decide)).add (bound_C _ _)
  exact (((bound_y K _).pow 7).mul (hl.pow 7)).mono (by decide)

theorem den_monic : MonicY (den K) 14 :=
  monic_vertical (span_monic.pow 7) (by rw [natDegree_pow,span_degree])

theorem weight_dvd (h : Bound (inward 1 2) P (-(k:ℤ))) (hk : 2*i+l ≤ k) :
    X^l ∣ coeffX P i := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have := h _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at this
  omega

theorem span_dvd (h : X^k ∣ f.comp (X+C 0)) (h' : X^k ∣ f.comp (X+C 1)) :
    span K^k ∣ f := by
  have hc := coprime_linear (v := X-C (1:K)) (z := 0) (by simp)
  have hv (z : K) (hz : X^k ∣ f.comp (X+C z)) : (X-C z)^k ∣ f := by
    obtain ⟨G,hG⟩ := hz
    have he := congrArg (fun g : Polynomial K => g.comp (X-C z)) hG
    simp only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at he
    exact ⟨_,he⟩
  simpa only [span,map_one,map_zero,sub_zero,mul_pow] using hc.pow.mul_dvd (hv _ h) (hv _ h')

theorem ends_dvd (h : ∀ z ε : K, EndPoint z ε →
    Bound (inward 1 2) (center z P) (-(k:ℤ))) (hk : 2*i+l ≤ k) :
    span K^l ∣ coeffX P i := by
  apply span_dvd
  · rw [← coeffX_center]
    exact weight_dvd (h _ _ (.inl ⟨rfl,rfl⟩)) hk
  rw [← coeffX_center]
  exact weight_dvd (h _ _ (.inr ⟨rfl,rfl⟩)) hk

theorem EndPoint.value (h : EndPoint z ε) (hf : coeffX P i = span K^k*f) :
    entry (center z P) i k = ε^k*f.eval z := by
  rw [← coeffX_coeff,coeffX_center,hf,mul_comp,pow_comp,h.shift,mul_pow,mul_assoc]
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,
    eval_mul,eval_pow,eval_add,eval_X,eval_C,zero_add,eval_comp,eval_add,eval_X,eval_C,zero_add]

theorem EndPoint.next (h : EndPoint z ε) (hf : coeffX P i = span K^k*f) :
    entry (center z P) i (k+1) =
      k*ε^(k-1)*f.eval z+ε^k*(derivative f).eval z := by
  rw [← coeffX_coeff,coeffX_center,hf,mul_comp,pow_comp,h.shift,mul_pow,mul_assoc,
    add_comm k,coeff_X_pow_mul]
  have hd (p : Polynomial K) : p.coeff 1 = (derivative p).eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  rw [hd,derivative_mul,derivative_pow,derivative_comp]
  simp only [derivative_add,derivative_X,derivative_C,add_zero,eval_add,eval_mul,
    eval_pow,eval_X,eval_C,eval_comp,zero_add,mul_one,one_mul]

end

end J2.TwoTwentyEight
