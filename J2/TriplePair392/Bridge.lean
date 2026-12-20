module

public import J2.TriplePair392.Source
public import J2.TriplePair392.Mirror

/-! # Passing the source conditions to both ends of the table -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

variable [CharZero K] {p q : Row K}

theorem symmetric (hp : p 10 0 = 1) (hq : q 14 0 = 1)
    (h : op (plane 5 p grid10) (plane 7 q grid14) = source f a b c)
    (ha : a ≠ 0) (hf : f.natDegree ≤ 2) :
    EvenRow grid10 p ∧ EvenRow grid14 q := by
  have hh (i : ℕ) (j : ℤ) (v : K)
      (he : slot i j (source f a b c) = v*(-2)^(49+i)) : bracket p q i j = v := by
    apply mul_right_cancel₀ (pow_ne_zero (49+i) (show (-2:K) ≠ 0 by norm_num))
    rw [← slot_op,h,he]
  have h₀ (i : ℕ) (j : ℤ) (hi : 3 ≤ i) : bracket p q i j = 0 :=
    hh _ _ _ (by rw [slot_high _ _ _ _ hi,zero_mul])
  obtain ⟨hz,hz'⟩ := slot_base hf a b c
  obtain ⟨t,t',s,s'⟩ := slot_two f a b c
  have hn : a/128 ≠ 0 := div_ne_zero ha (by norm_num)
  apply Edge.symmetry (κ := a/128)
  · exact ⟨hp,hq,hn,h₀,hh _ _ _ t,hh _ _ _ s,hh _ _ _ (by rw [hz,zero_mul])⟩
  · refine ⟨by simpa [reflect] using hp,by simpa [reflect] using hq,hn,?_,?_,?_,?_⟩
    · intro i j hi
      rw [bracket_reflect,h₀ _ _ hi,neg_zero]
    · rw [bracket_reflect,hh 2 (-7) (-(a/128)) t',neg_neg]
    · rw [bracket_reflect,hh 2 (-5) (7*(a/128)) s',neg_mul]
    · rw [bracket_reflect,hh 0 (-7) 0 (by rw [hz',zero_mul]),neg_zero]

end J2.TriplePair392
