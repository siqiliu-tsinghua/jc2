module

public import J2.Twenty345.Link

/-! # The clock equation on two concentric sets of five roots -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Circular
open Polynomial Poles ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {K : Type*} [Field K] {s : Finset K} {m : K → ℕ}
    {f A U L T G : K[X]} {u c v b l g₀ k z w s₀ : K}

private theorem translate (h : bracket T 1 L G = C u) (d : K) :
    bracket (T.comp (X+C d)) 1 (L.comp (X+C d)) (G.comp (X+C d)) = C u := by
  simpa [bracket,derivative_comp] using congrArg (compRingHom (X+C d)) h

private theorem expand (b l g₀ : K) :
    bracket (X^5+C b) 1 (X^5+C l) (X*(X^5+C g₀)) =
      C (5*(l+5*g₀-7*b))*X^10+C (10*(3*l*g₀-b*g₀-3*b*l))*X^5-C (5*b*l*g₀) := by
  norm_num [bracket,derivative_mul,derivative_pow,map_ofNat]
  ring

private theorem relations [CharZero K]
    (h : bracket (X^5+C b) 1 (X^5+C l) (X*(X^5+C g₀)) = C u) :
    6*l^2-14*l*b+14*b^2 = 0 := by
  rw [expand] at h
  have ha := congrArg (fun p : K[X] => p.coeff 10) h
  have hb := congrArg (fun p : K[X] => p.coeff 5) h
  simp only [coeff_add,coeff_sub,coeff_C,coeff_C_mul_X_pow] at ha hb
  norm_num at ha hb
  linear_combination (6*l-2*b)*ha - 10*hb

theorem shape [CharZero K] (h : Link f s m u c A U v) (s₀ b : K) (hb : b ≠ 0)
    (ht : (nodes (group f 3)).comp (X+C s₀) = X^5+C b)
    (hl : (part s id m 1).comp (X+C s₀) = X^5+C l)
    (hg : (part s id m 0).comp (X+C s₀) = X*(X^5+C g₀)) :
    ∃ α : K, 6*α^2-14*α+14 = 0 ∧ f.comp (X+C s₀) = (X^5+C b)^3*(X^5+C (α*b)) := by
  have he := h.equation
  dsimp only at he
  rw [h.triples,Column.empty h.shape] at he
  have hh := translate he s₀
  rw [ht,hl,hg] at hh
  refine ⟨l/b,?_,?_⟩
  · field_simp
    linear_combination relations hh
  · conv_lhs => rw [h.split h.shape,mul_comp,pow_comp,ht,hl]
    rw [div_mul_cancel₀ _ hb]

end J2.Twenty345.Circular
