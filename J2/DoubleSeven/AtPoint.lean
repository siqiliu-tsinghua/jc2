module

public import J2.DoubleSeven.Coefficients
public import J2.DoubleSeven.Quartic

/-! # Values and two derivatives at each multiplicity-seven endpoint -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

variable {K : Type*} [Field K] [CharZero K]
    {A B a b D E F G H W V : K[X]} {u w c m s J ε z : K}
    {P Q R Z S : Plane K} {i j k : ℕ}

open TwoTwentyEight

section
omit [CharZero K]

private theorem derivative_one (V : K[X]) :
    (V.comp (X+C z)).coeff 1 = (derivative V).eval z := by
  have he := congrArg (eval 0) (derivative_comp V (X+C z))
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at he
  simpa using he

private theorem derivative_two (V : K[X]) :
    2*(V.comp (X+C z)).coeff 2 = (derivative (derivative V)).eval z := by
  have he := congrArg (fun B : K[X] => B.coeff 1) (derivative_comp V (X+C z))
  rw [coeff_derivative,derivative_add,derivative_C,derivative_X,add_zero,one_mul,
    derivative_one] at he
  norm_num at he
  linear_combination he

private theorem endpoint_second (e : EndPoint z ε) (h : coeffX Z i = span K^k*V)
    (hk : k = 0 ∨ k = 2 ∨ k = 4) :
    2*entry (center z Z) i (k+2) =
      k*((k:K)-1)*V.eval z+2*k*ε*(derivative V).eval z+(derivative (derivative V)).eval z := by
  rw [← coeffX_coeff,coeffX_center,h,mul_comp,pow_comp,e.shift,mul_pow,mul_assoc,add_comm k,
    coeff_X_pow_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((X+C ε)^k : K[X]).coeff a*(V.comp (X+C z)).coeff b)]
  have h₀ : (V.comp (X+C z)).coeff 0 = V.eval z := by simp [coeff_zero_eq_eval_zero]
  have hs := derivative_two (z := z) V
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceSub,h₀,derivative_one,
    coeff_X_add_C_pow]
  rcases hk with rfl|rfl|rfl <;> rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [Nat.choose] at hs ⊢ <;> linear_combination hs

private theorem first_coefficient (F G : K[X]) (hj : j ≤ 4) :
    (firstRow ε c F G).coeff (j+1) = 2*G.coeff (j+1)-14*ε*F.coeff j := by
  rw [firstRow,coeff_add,coeff_sub]
  simp only [mul_assoc,coeff_ofNat_mul,coeff_C_mul,coeff_X_mul,coeff_X_pow,
    ite_eq_right (show ¬j+1 = 7 by omega)]
  ring

private theorem second_coefficient (F G H : K[X]) :
    (secondRow ε F G H).coeff (j+2) =
      4*H.coeff (j+2)-28*ε*G.coeff (j+1)+112*F.coeff j := by
  simp only [secondRow,coeff_add,coeff_sub,mul_assoc,coeff_ofNat_mul,
    coeff_C_mul,coeff_X_mul,coeff_X_pow_mul]

/-- The three physical coefficients based at an even exponent k. -/
structure D2 (z ε : K) (V F G H : K[X]) (k : ℕ) : Prop where
  value : F.coeff k = ε*V.eval z
  first : G.coeff (k+1) = 2*ε*(derivative V).eval z+(2*(k:K)-14)*V.eval z
  second : H.coeff (k+2) =
    2*ε*(derivative (derivative V)).eval z+(4*(k:K)-28)*(derivative V).eval z+
      (2*k*((k:K)-1)-28*k+112)*ε*V.eval z

theorem read_D2 (e : EndPoint z ε) (s : Site P Q (MvPolynomial.C ε*center z Z) m J)
    (h : coeffX Z i = span K^k*V) (hk : k = 0 ∨ k = 2 ∨ k = 4) (hi : 2*i+k=14) (c : K) :
    let W := MvPolynomial.C ε*center z Z
    let F := line 14 0 W
    let G := line 14 1 W
    D2 z ε V F (firstRow ε c F G) (secondRow ε F G (line 14 2 W)) k := by
  have h₀ := e.value h
  have h₁ := e.next h
  have h₂ := endpoint_second e h hk
  have h₃ : ε^k = 1 := by
    rcases hk with rfl|rfl|rfl <;> rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have h₄ : (k:K)*ε^(k-1) = (k:K)*ε := by
    rcases hk with rfl|rfl|rfl <;> rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  rw [h₃,one_mul] at h₀
  rw [h₄,h₃,one_mul] at h₁
  have h₅ : (line 14 0 (MvPolynomial.C ε*center z Z)).coeff k = ε*V.eval z := by
    rw [line_entry (d := 14) s.z (k := i) (by omega),entry_scale,h₀]
  refine ⟨h₅,?_,?_⟩
  · rw [first_coefficient _ _ (by omega),h₅,line_entry (d := 14) s.z (k := i) (by omega),entry_scale,h₁]
    linear_combination ((2*(k:K)-14)*V.eval z)*e.sq
  rw [second_coefficient,h₅,line_entry (d := 14) s.z (k := i) (by omega),line_entry (d := 14) s.z (k := i) (by omega),
    entry_scale,entry_scale,h₁]
  linear_combination 2*ε*h₂ - 28*((k:K)*ε*V.eval z+(derivative V).eval z)*e.sq +
    4*(k:K)*(derivative V).eval z*e.sq

end

end J2.DoubleSeven
