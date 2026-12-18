module

public import J2.Twelve375.Moment
public import J2.Coefficients.Horizontal

/-! # Columns at the vertical residue -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}
variable {t : Jet K} {d : K}
open Check

theorem Sheet.fixed (h : Sheet P k a) :
    MonicY P (2*k) ∧ border P = X^(2*k) := by
  have hs : ∀ i j, entry P i j ≠ 0 → i+2*j ≤ 4*k ∧ 4*k ≤ 3*i+2*j := by
    intro i j hi
    have hv := h.allowed hi
    simp only [inside,decide_eq_true_eq] at hv
    exact hv.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u hu
    rw [wt_axis]
    have hv := hs (u 0) (u 1) (by rw [entry,idx_eta]; exact MvPolynomial.mem_support_iff.mp hu)
    omega
  · ext i
    rw [slice_coeff,coeff_one]
    split
    · subst i; exact h.lead
    by_contra hh
    have := hs _ _ hh
    omega
  ext j
  rw [border_coeff,coeff_X_pow]
  split
  · subst j; exact h.lead
  by_contra hh
  have := hs _ _ hh
  omega

theorem Sheet.first_zero (h : Sheet P k a) (he : entry P 1 (2*k-1) = 0) :
    coeffX P 1 = 0 := by
  ext j
  rw [coeffX_coeff,coeff_zero]
  by_contra hn
  have hl := h.allowed hn
  simp only [inside,decide_eq_true_eq] at hl
  exact hn (by rw [show j = 2*k-1 by omega,he])

theorem Sheet.second_shape (h : Sheet P k a) (hk : 2 ≤ k) :
    coeffX P 2 =
      C (entry P 2 (2*k-3))*X^(2*k-3) + C (entry P 2 (2*k-2))*X^(2*k-2) +
      C (entry P 2 (2*k-1))*X^(2*k-1) := by
  ext j
  simp only [coeffX_coeff,coeff_add,coeff_C_mul_X_pow]
  by_cases h₁ : j = 2*k-3
  · rw [ite_eq_left h₁,ite_eq_right (by omega),ite_eq_right (by omega),add_zero,add_zero,h₁]
  by_cases h₂ : j = 2*k-2
  · rw [ite_eq_right h₁,ite_eq_left h₂,ite_eq_right (by omega),zero_add,add_zero,h₂]
  by_cases h₃ : j = 2*k-1
  · rw [ite_eq_right h₁,ite_eq_right h₂,ite_eq_left h₃,zero_add,zero_add,h₃]
  rw [ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,zero_add,zero_add]
  by_contra hn
  have he := h.allowed hn
  simp only [inside,decide_eq_true_eq] at he
  omega

theorem Tidy.other_first [CharZero K] (h : Tidy P Q t d J) : entry Q 1 9 = 0 := by
  have he := h.rows 0 0 1 15
  rw [show equation 1 15 =
      [(tag 3 0 6*tag 5 1 9,-3),
       (tag 3 1 5*tag 5 0 10,5)] by decide +kernel] at he
  have hP : entry P 0 6 = 1 := h.left.lead
  simp (disch := decide) only [Check.eval,value_mul,read_P,read_Q,hP,h.first] at he
  norm_num at he
  exact he

theorem source_column (t : Jet K) (d : K) :
    entry (t.shape (x K) (line d)^2) 2 7 = -360*d^2-72*t.a := by
  let σ := assign (0:Plane K) 0 t 1 d 0 0
  have ht : ∀ i < 7, value σ (label i) = t.coef i := by
    intro i hi
    rw [show σ = _ from rfl,read_head (by omega)]
    simp [atSlot,hi]
  have hj : value σ (label 7) = 1 := by unfold σ; rw [read_head (by decide)];rfl
  have hd : value σ (label 8) = d := by unfold σ; rw [read_head (by decide)];rfl
  have hh := (start σ).expand 1 (sourceRow 12 8)
  rw [read_source ht hj hd,Nat.cast_one,one_mul,map_one,one_mul,← slice_coeff,
    show slice (y K*_) 8 = _ from slice_y_mul _ 7,slice_coeff,
    show entry (x K^10*_) 12 7 = _ from entry_pad _ 2 7 10,
    show expand [] 1 (sourceRow 12 8) =
      [(label 0*label 2*label 7,-72),(label 1*label 1*label 7,-120),
       (label 0*label 1*label 7*label 8,-720),(label 0*label 0*label 7*label 8*label 8,-360)]
        by decide +kernel] at hh
  simp (disch := decide) only [Check.eval,value_mul,ht,hd,hj,Jet.coef] at hh
  norm_num at hh
  linear_combination -hh

theorem source_border (t : Jet K) (d : K) :
    border (t.shape (x K) (line d)^2) = (1-X)^10 := by
  simp [Jet.shape,line,← pow_mul]

end J2.Twelve375
