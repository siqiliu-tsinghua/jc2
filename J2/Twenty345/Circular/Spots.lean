module

public import J2.Twenty345.Circular.Local

/-! # Equality of the five local parameters from their squares and seventh powers -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Circular
open Polynomial Poles ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {K : Type*} [Field K] {s : Finset K} {m : K → ℕ}
    {f A U L T G : K[X]} {u c v b l g₀ k z w s₀ : K}
variable {P Q R : Plane K} {a : K → K} {J : K}
variable [CharZero K]

private theorem equal (h : Link f s m u c A U v)
    (ht : (nodes (group f 3)).comp (X+C s₀) = X^5+C b)
    (hl : (part s id m 1).comp (X+C s₀) = X^5+C l)
    (hs : Spots P Q f J (fun _ => 0) a)
    (hA : ∀ z ∈ group f 3, A.eval z = first f a z*(derivative (nodes (group f 3))).eval z)
    (ha : A.comp (X+C s₀) = C k*X)
    (hz : z ∈ group f 3) (hw : w ∈ group f 3) : a z = a w := by
  have h₂ : a z^2 = a w^2 := by
    have h₁ := square h ht hl ha hz (hA z hz)
    have h₀ : k ≠ 0 := by
      intro e
      have hv := congrArg (eval (z-s₀)) ha
      rw [eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,e,map_zero,zero_mul,eval_zero,
        hA z hz] at hv
      exact mul_ne_zero (hs z hz).first_ne (nodes_simple hz) hv
    exact mul_right_cancel₀ (right_ne_zero_of_mul (h₁.trans_ne (by norm_num [h₀])))
      (h₁.trans (square h ht hl ha hw (hA w hw)).symm)
  have h₇ : a z^7 = a w^7 := by
    have hh := (hs z hz).source.symm.trans (hs w hw).source
    rw [← (same_fifth h ht hl hz).trans (same_fifth h ht hl hw).symm] at hh
    exact mul_left_cancel₀ (by norm_num : (189:K) ≠ 0)
      (mul_right_cancel₀ (pow_ne_zero 5 (hs z hz).unit) hh)
  apply mul_right_cancel₀ (pow_ne_zero 6 (hs z hz).ne)
  calc
    _ = a z^7 := by ring
    _ = a w^7 := h₇
    _ = a w*(a w^2)^3 := by ring
    _ = a w*a z^6 := by rw [← h₂]; ring

theorem parameter (h : Link f s m u c A U v)
    (ht : (nodes (group f 3)).comp (X+C s₀) = X^5+C b)
    (hl : (part s id m 1).comp (X+C s₀) = X^5+C l)
    (hs : Spots P Q f J (fun _ => 0) a)
    (hA : ∀ z ∈ group f 3, A.eval z = first f a z*(derivative (nodes (group f 3))).eval z)
    (ha : A.comp (X+C s₀) = C k*X) :
    ∃ a₀ : K, a₀ ≠ 0 ∧ (∀ z ∈ group f 3, a z = a₀) ∧
      ∀ z ∈ group f 3, curved f a z = -25*a₀/2*(z-s₀)^8*first f a z := by
  have hn : (group f 3).card = 5 := by rw [← h.roots];exact h.shape.triples
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (group f 3).card by omega)
  have he (z) (hz : z ∈ group f 3) := equal h ht hl hs hA ha hz hw
  refine ⟨a w,(hs w hw).ne,he,?_⟩
  intro z hz
  rw [curved,(at_root ht hz).2,first,second,he z hz]
  generalize z-s₀ = r
  ring

end J2.Twenty345.Circular
