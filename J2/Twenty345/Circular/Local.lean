module

public import J2.Twenty345.Circular.Shape

/-! # The amplitude and derivative at the five translated roots -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Circular
open Polynomial Poles ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {K : Type*} [Field K] {s : Finset K} {m : K → ℕ}
    {f A U L T G : K[X]} {u c v b l g₀ k z w s₀ : K}
variable {P Q R : Plane K} {a : K → K} {J : K}

theorem at_root (ht : (nodes (group f 3)).comp (X+C s₀) = X^5+C b)
    (hz : z ∈ group f 3) :
    (z-s₀)^5 = -b ∧ (derivative (nodes (group f 3))).eval z = 5*(z-s₀)^4 := by
  have hv := congrArg (eval (z-s₀)) ht
  have hd := congrArg derivative ht
  have hn : (nodes (group f 3)).eval z = 0 := by rw [nodes_split hz];simp
  rw [eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,hn,eval_add,eval_pow,eval_X,eval_C] at hv
  have h₁ := congrArg (eval (z-s₀)) hd
  exact ⟨eq_neg_of_add_eq_zero_left hv.symm,by
    simpa [derivative_comp,derivative_pow,eval_comp] using h₁⟩

theorem strength (h : Link f s m u c A U v)
    (ht : (nodes (group f 3)).comp (X+C s₀) = X^5+C b)
    (hl : (part s id m 1).comp (X+C s₀) = X^5+C l) (hz : z ∈ group f 3) :
    amplitude f 3 z = (5*(z-s₀)^4)^3*(l-b) := by
  obtain ⟨hx,hd⟩ := at_root ht hz
  have hv := congrArg (eval (z-s₀)) hl
  rw [eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,
    eval_add,eval_pow,eval_X,eval_C,hx,neg_add_eq_sub] at hv
  rw [nodes_amplitude hz (h.split h.shape),hd,hv]

theorem same_fifth (h : Link f s m u c A U v)
    (ht : (nodes (group f 3)).comp (X+C s₀) = X^5+C b)
    (hl : (part s id m 1).comp (X+C s₀) = X^5+C l) (hz : z ∈ group f 3) :
    (amplitude f 3 z)^5 = (5^5*(-b)^4)^3*(l-b)^5 := by
  rw [strength h ht hl hz,mul_pow,← pow_mul,Nat.mul_comm 3 5,pow_mul,mul_pow,
    ← pow_mul (z-s₀),Nat.mul_comm 4 5,pow_mul (z-s₀),(at_root ht hz).1]

theorem square [CharZero K] (h : Link f s m u c A U v)
    (ht : (nodes (group f 3)).comp (X+C s₀) = X^5+C b)
    (hl : (part s id m 1).comp (X+C s₀) = X^5+C l)
    (ha : A.comp (X+C s₀) = C k*X)
    (hz : z ∈ group f 3)
    (hA : A.eval z = first f a z*(derivative (nodes (group f 3))).eval z) :
    a z^2*(3*5^4*(l-b)*(-b)^3) = 4*k := by
  obtain ⟨hx,hd⟩ := at_root ht hz
  have hn : z-s₀ ≠ 0 := fun he => nodes_simple hz (by rw [hd,he];norm_num)
  have hv := congrArg (eval (z-s₀)) ha
  rw [eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,hA,first,strength h ht hl hz,
    hd,eval_mul,eval_C,eval_X] at hv
  rw [← hx]
  apply mul_right_cancel₀ hn
  generalize z-s₀ = r at hv ⊢
  linear_combination 4*hv

end J2.Twenty345.Circular
