module

public import J2.Seven360.Fourth.Anchor
public import J2.Seven360.Fourth.Diagonal.Plate

/-! # Extracting the exact polynomial profile from the finite observations -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


open Diagonal

theorem Aligned.trace_at (p : Aligned Z z b c L B)
    (hi : i ≤ 3) (hj : j ≤ 1) (he : i = 0 → j = 0)
    (hk : k < 10) (hl : 2*k+j+i ≤ 16) :
    (Diagonal.trace 2 10 (square z b c L) B (X^(5-i-j)*L^j)).coeff k =
      observed Z z b c i j k := by
  rw [Diagonal.trace_at _ _ _ hk,p _ _ _ hi hj he hl,
    show X^5 = X^(i+j)*X^(5-i-j) by rw [← pow_add,show i+j+(5-i-j) = 5 by omega],
    mul_assoc (X^(i+j)),show 2*k+j+i = 2*k+(i+j) by omega,coeff_X_pow_mul,shot]
  ring_nf

theorem Aligned.mark (p : Aligned Z z b c L B) (h : Chosen Z z b c i R)
    (hi : 1 ≤ i) (hi' : i ≤ 3) (hj : j ≤ 1) (hn : i+j ≤ 2*n-2) :
    ind K^n * diag 2 10 (square z b c L) B (X^(5-i-j)*L^j) =
      ind K^n * image (2*i) (block Z z b c i j) := by
  apply drop_mul
  intro k hk
  rw [p.trace_at hi' hj (by omega) (by omega) (by omega),h.rev]

theorem Aligned.profile (p : Aligned Z z b c L B) (hl : L.eval 0 ≠ 0)
    (h₀ : ∀ k, observed Z z b c 0 0 k = 0)
    (hf : observed Z z b c 1 0 2 ≠ 0)
    (h₁ : Chosen Z z b c 1 N) (h₂ : Chosen Z z b c 2 H) (h₃ : Chosen Z z b c 3 R) :
    Profile (z^2) b c (observed Z z b c 1 0 2) (observed Z z b c 1 1 2)
      (block Z z b c 2 0) (block Z z b c 2 1)
      (block Z z b c 3 0) (block Z z b c 3 1) := by
  have hd : Bounds (block Z z b c 2 0) (block Z z b c 2 1)
      (block Z z b c 3 0) (block Z z b c 3 1) :=
    ⟨p.small (by decide) (by decide) (by decide) (by decide),
      p.small (by decide) (by decide) (by decide) (by decide),
      p.small (by decide) (by decide) (by decide) (by decide),
      p.small (by decide) (by decide) (by decide) (by decide)⟩
  apply Coefficients.profile (A := square z b c L) (B := B) (L := L)
    _ hf hd (by simp [square,hl]) (by unfold square;ring)
  have h₁₀ := p.mark (n := 2) (j := 0) h₁ (by decide) (by decide) (by decide) (by decide)
  have h₁₁ := p.mark (n := 2) (j := 1) h₁ (by decide) (by decide) (by decide) (by decide)
  have h₂₀ := p.mark (n := 2) (j := 0) h₂ (by decide) (by decide) (by decide) (by decide)
  have h₂₁ := p.mark (n := 3) (j := 1) h₂ (by decide) (by decide) (by decide) (by decide)
  have h₃₀ := p.mark (n := 3) (j := 0) h₃ (by decide) (by decide) (by decide) (by decide)
  have h₃₁ := p.mark (n := 3) (j := 1) h₃ (by decide) (by decide) (by decide) (by decide)
  norm_num only [Nat.reduceSub,Nat.reduceMul,pow_zero,mul_one,pow_one] at h₁₀ h₁₁ h₂₀ h₂₁ h₃₀ h₃₁
  rw [p.constant (by decide),image,reflect_C,map_mul,map_pow] at h₁₀ h₁₁
  rw [image,show 4 = 3+1 from rfl,extend (hd.odd.trans (by decide)),map_mul] at h₂₀
  rw [image,show 4 = 3+1 from rfl,extend hd.even,map_mul] at h₂₁
  refine ⟨?_,?_,?_,?_,?_,h₃₀,h₃₁⟩
  · rw [show ind K = (ind K)^1 by rw [pow_one],show (0 : Tr K 10) = ind K^1*drop 10 0 by simp]
    apply drop_mul
    intro k hk
    have ht := p.trace_at (i := 0) (j := 0) (k := k) (by decide) (by decide) (by decide)
      (by omega) (by omega)
    simpa only [Nat.sub_zero,pow_zero,mul_one,h₀,coeff_zero] using ht
  · simp only [ind,scalar] at *
    linear_combination h₁₀
  · simp only [ind,scalar] at *
    linear_combination h₁₁
  · simp only [image,ind] at *
    linear_combination h₂₀
  simp only [image,ind] at *
  linear_combination h₂₁

end Fourth

end J2.Seven360
