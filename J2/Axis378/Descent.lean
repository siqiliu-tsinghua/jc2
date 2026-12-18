module

public import J2.Axis378.Strip

/-! # Descending the high rows of the divergence identity -/

@[expose] public section
noncomputable section
namespace J2.Axis378
open Residue Poles
open scoped Classical

open IntegralAxis IntegralThree TwoRoots MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T : Plane K} {f g A B R : Polynomial K}
    {z a b c d u v w J : K} {i j m n k e : ℕ}

variable {D : Plane K}

theorem Flow.outside (h : Flow F U V D) (hi : 39 < 3*i+j) :
    entry U i j = 0 ∧ entry V i (j+1) = 0 := by
  constructor
  · by_contra he
    have := h.boundU _ (mem_support_iff.mpr he)
    rw [wt_dir,idx_left,idx_right] at this
    omega
  by_contra he
  have := h.boundV _ (mem_support_iff.mpr he)
  rw [wt_dir,idx_left,idx_right] at this
  omega

def stripU : Mask := fun i j =>
  decide (3*i+j ≤ 39 ∧ (j = 0 ∨ 3*i+j < 28 ∨ i = 9 ∧ j = 1))
def stripV : Mask := fun i j =>
  decide (3*i+j ≤ 40 ∧ (j ≤ 1 ∨ 3*i+j < 29 ∨ i = 9 ∧ j = 2))

variable [CharZero K]

theorem Flow.strip (h : Flow F U V D) (hf : Shape F 2 10 16) (hd : Fits D shiftD)
    (hj : 0 < j) (hi : 28 ≤ 3*i+j) (hne : ¬(i = 9 ∧ j = 1)) :
    entry U i j = 0 ∧ entry V i (j+1) = 0 := by
  suffices ∀ n k l : ℕ, 39 < l+n → 0 < l → 28 ≤ 3*k+l → ¬(k = 9 ∧ l = 1) →
      entry U k l = 0 ∧ entry V k (l+1) = 0 from this 40 i j (by omega) hj hi hne
  intro n
  induction n with
  | zero => exact fun k l hl _ _ _ => h.outside (by omega)
  | succ n ih =>
    intro k l hl hp hw hx
    by_cases ht : 39 < 3*k+l
    · exact h.outside ht
    have ha := h.leading hf hd hp hw (fun a b hb hh =>
      ih a b (by omega) (by omega) hh (by omega))
    have hb := h.divergence k l
    have hz : entry D k l = 0 := by
      by_contra he
      have : k+4*l ≤ 13 := of_decide_eq_true (hd _ _ he)
      omega
    rw [hz,mul_zero] at ha hb
    have hu : entry U k l = 0 := by
      by_cases he : 5*k = l+1
      · have hh : k = 4 ∧ l = 19 ∨ k = 5 ∧ l = 24 := by omega
        rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact h.pin
        · exact h.top
      have hc : 5*(k:K) - (l+1:K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
      apply mul_left_cancel₀ hc
      rw [mul_zero]
      linear_combination 5*hb - ((l:K)+1)/2*ha
    refine ⟨hu,?_⟩
    rw [hu,mul_zero,zero_add] at ha
    exact (mul_eq_zero.mp ha).resolve_left (by norm_num)

theorem Flow.regular (h : Flow F U V D) (hf : Shape F 2 10 16) (hd : Fits D shiftD) :
    Fits U stripU ∧ Fits V stripV := by
  constructor
  · intro i j he
    have hb : 3*i+j ≤ 39 := le_of_not_gt fun hg => he (h.outside hg).1
    by_cases hh : j = 0 ∨ 3*i+j < 28 ∨ i = 9 ∧ j = 1
    · exact decide_eq_true ⟨hb,hh⟩
    exact (he (h.strip hf hd (by omega) (by omega) (by omega)).1).elim
  intro i j he
  have hb := h.boundV _ (mem_support_iff.mpr he)
  rw [wt_dir,idx_left,idx_right] at hb
  by_cases hh : j ≤ 1 ∨ 3*i+j < 29 ∨ i = 9 ∧ j = 2
  · exact decide_eq_true ⟨by omega,hh⟩
  obtain _|j := j
  · omega
  exact (he (h.strip hf hd (by omega) (by omega) (by omega)).2).elim

theorem Flow.defect (h : Flow F U V D) (hf : Shape F 2 10 16) (hd : Fits D shiftD)
    (hne : entry D 9 1 ≠ 0) :
    3*entry U 9 1 + 7*entry V 9 2 - 16*entry D 9 1 ≠ 0 := by
  have ha := h.leading hf hd (i := 9) (j := 1) (by decide) (by decide)
    (fun _ _ hl hw => h.strip hf hd (by omega) hw (by omega))
  have hb := h.divergence 9 1
  norm_num at hb
  intro he
  apply mul_ne_zero (by norm_num : (88:K) ≠ 0) hne
  linear_combination 43*he - 57/2*ha - 8*hb

end J2.Axis378
