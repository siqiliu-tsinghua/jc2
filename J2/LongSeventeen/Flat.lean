module

public import J2.LongSeventeen.Coefficients

/-! # Flat residue patterns force a forbidden tail -/

@[expose] public section
noncomputable section
namespace J2.LongSeventeen
open Polynomial GD Seventeen

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}
variable {T U S V L : K[X]}
variable [CharZero K] {z v c : K}
variable (w : Marked m P Q H J) (b : Tail H T (m-17)) (a : Site P Q f g s (H.coeff 17) J)

omit [CharZero K] in
include w b in
theorem zero_row (n : ℕ) : entry P 0 (n+34) = (T*T).coeff n := by
  rw [← coeffX_coeff,coeffX_zero,w.first,b.factor,mul_pow,← pow_mul,show 17*2 = 34 by rfl,
    coeff_X_pow_mul,sq]

include w b a in
theorem two_coeff (hs : Seventeen.row 34 1 P = 0) (hv : Flow (border (ramify 34 P))
    (border (ramify 51 Q)) (Seventeen.row 34 2 P) (Seventeen.row 51 2 Q) z v c) :
    T.coeff 1 = 0 ∧ T.coeff 2 = 16*v*H.coeff 17 := by
  have h₁ := row_entry (d := 34) (k := 0) (i := 1) (j := 1+34) a.p rfl
  have h₂ := (Seventeen.Site.high a hv).1
  rw [hs,coeff_zero,zero_row w b 1] at h₁
  rw [show 36 = 2+34 by rfl,zero_row w b 2,b.low] at h₂
  norm_num [convolution,Finset.sum_range_succ] at h₁ h₂
  have he : T.coeff 1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) b.unit)
    linear_combination -h₁
  have he' : T.coeff 2 = 16*v*H.coeff 17 := by
    rw [b.low]
    rw [he] at h₂
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) b.unit)
    linear_combination h₂
  exact ⟨he,he'⟩

include w b a in
theorem flat_coeff {M : ℕ → ℕ → K} (t : Values P Q M)
    (hs : M 7 2 = 0) (hr : M 7 1 = 0) (hd : M 8 4 = 0) :
    T.coeff 1 = 0 ∧ T.coeff 2 = 0 := by
  obtain ⟨z,v,c,hv,h₁,h₂⟩ := t.corrected a hs hr (d := 0) (by rw [hd,zero_mul])
  obtain ⟨ht,he⟩ := two_coeff w b a (t.quiet a hs) hv
  refine ⟨ht,?_⟩
  rw [he]
  suffices v = 0 by rw [this,mul_zero,zero_mul]
  by_contra hn
  apply a.jet.test 2 (-5) 0 (by decide) (by decide) (by decide)
  push_cast
  apply mul_left_cancel₀ hn
  linear_combination 1/4*s.coeff 6*h₂ - s.coeff 7*h₁

theorem exclude_zero [IsAlgClosed K] (w : Marked 24 P Q H J)
    (a : Site P Q f g s (H.coeff 17) J) (hdbl : ∃ t : K, t ≠ 0 ∧ H.rootMultiplicity t = 2)
    {M : ℕ → ℕ → K} (t : Values P Q M)
    (hs : M 7 2 = 0) (hr : M 7 1 = 0) (hd : M 8 4 = 0) : False := by
  obtain ⟨T,b⟩ := tail w
  obtain ⟨h₁,h₂⟩ := flat_coeff w b a t hs hr hd
  exact b.bend w hdbl h₁ h₂

end J2.LongSeventeen
