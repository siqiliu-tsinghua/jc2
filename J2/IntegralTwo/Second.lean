module

public import J2.IntegralTwo.First
public import J2.IntegralAxis.Transport

/-! # The transported second row of the quadratic and quintic pair -/

@[expose] public section
noncomputable section
namespace J2.IntegralTwo
open Polynomial IntegralAxis Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}

theorem System.subtract_square (hr : System A B F (G+C a*A^2) H I N j h U V) :
    vari 1 A B F G = C h ∧ vari 2 A B H (I-2*C a*A*F) + br 1 4 F G = U := by
  obtain ⟨_,h₁,h₂,_⟩ := hr
  simp only [vari,br,map_add,map_sub,derivative_mul,derivative_pow,derivative_C,
    derivative_ofNat] at h₁ h₂ ⊢
  norm_num [map_ofNat] at h₁ h₂ ⊢
  constructor
  · linear_combination h₁
  · linear_combination h₂

theorem second_row (hf : vari 1 A B (flow k 2 s u A) (flow k 5 s u B) = C h)
    (hg : vari 2 A B H I + br 1 4 (flow k 2 s u A) (flow k 5 s u B) = C w) :
    vari 2 A B (2*H-flow k 1 s u (flow k 2 s u A))
      (2*I-flow k 4 s u (flow k 5 s u B)) = C (2*w-(1-5*k)*s*h) := by
  have hh := congrArg (push k 5 s u) hf
  rw [vari,push_add,push_br 0 4,push_br 1 3] at hh
  have hl : push k 5 s u (C h) = C ((1-5*k)*s*h) := by
    simp only [push,flow,map_mul,map_sub,map_one,map_natCast,map_ofNat,Nat.cast_ofNat,
      derivative_C]
    ring
  rw [hl] at hh
  rw [map_sub,map_mul (C : K →+* Polynomial K) 2,map_ofNat,← hg,← hh]
  simp only [vari,br,map_sub,derivative_mul,derivative_ofNat]
  norm_num
  ring

variable [CharZero K]

theorem response (hk : 0 < k) (ha : A.natDegree = 2*k) (hb : B.natDegree = 5*k)
    (hj : j ≠ 0) (he : br 2 5 A B = C j) (hf : F.natDegree < 2*k)
    (hr : vari 2 A B F G = C h) :
    ∃ a b d : K, F = flow k 2 a b A+C d := by
  have hh : C h = C j*C (h/j) := by rw [← map_mul,mul_div_cancel₀ _ hj]
  obtain ⟨W,h₁,_⟩ := solve (m := 5) (by decide : 2 ≤ 2) rfl hj he (hr.trans hh)
  obtain ⟨a,T,ht,rfl⟩ := wedge ha hk (by decide) hf (natDegree_C _).le hb (by simp [he]) h₁
  rw [eq_X_add_C_of_natDegree_le_one ht,Nat.cast_ofNat] at h₁
  let s := T.coeff 1
  let u := T.coeff 0
  have h₂ : 5*F = 5*flow k 2 s u A + 2*(C (h/j-(1-5*k)*s)*A)-C (a*j) := by
    rw [h₁,map_mul C a j,← he]
    simp only [br,flow,s,u,derivative_mul,map_add,derivative_C,derivative_X,map_sub,
      map_mul,map_natCast,map_one,map_ofNat,Nat.cast_ofNat]
    ring
  have h₃ := congrArg (fun f : Polynomial K => f.coeff (2*k)) h₂
  have ht' := flow_drop s u ha.le (by omega)
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt hf,
    coeff_eq_zero_of_natDegree_lt ht',coeff_C,show 2*k ≠ 0 by omega,ite_false,mul_zero,
    zero_add,sub_zero] at h₃
  have hn : A.coeff (2*k) ≠ 0 := by
    rw [← ha,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have h₄ := (mul_eq_zero.mp ((mul_eq_zero.mp h₃.symm).resolve_left (by norm_num))).resolve_right hn
  rw [h₄,map_zero C,zero_mul,mul_zero,add_zero] at h₂
  refine ⟨s,u,-(a*j)/5,?_⟩
  have h₅ : 5*C (-(a*j)/5) = -C (a*j) := by
    rw [← map_ofNat C,← map_mul,mul_div_cancel₀ _ (by norm_num : (5:K) ≠ 0),map_neg]
  apply mul_left_cancel₀ (by norm_num : (5:Polynomial K) ≠ 0)
  linear_combination h₂ - h₅

end J2.IntegralTwo
