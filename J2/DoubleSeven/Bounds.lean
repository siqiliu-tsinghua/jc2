module

public import J2.DoubleSeven.Line

/-! # The two strings of zero moments shorten all three numerators -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
    {F G H' L U' V' A D b₀ b₁ b₂ b₃ : K[X]} {α : K} {r : ℕ}
open TwoTwentyEight

omit [CharZero K] [IsAlgClosed K] in
theorem trim (hd : p.natDegree < 2*k) (ht : d+j+1 = 2*k)
    (h : ∀ i < j, rho k (X^i*p) = 0) : p.natDegree ≤ d := by
  rcases rho_bound hd h with hh|rfl
  · omega
  simp

omit [CharZero K] [IsAlgClosed K] in
theorem normalized_degree (w : Profile Z i l (C α*p)) (ha : α ≠ 0) :
    p.natDegree ≤ 13-2*l := by
  by_cases hp : p = 0
  · simp [hp]
  have hh := w.degree
  rw [natDegree_mul (span_monic.pow _).ne_zero (mul_ne_zero (C_ne_zero.mpr ha) hp),
    natDegree_pow,span_degree,natDegree_C_mul ha] at hh
  omega

structure Short (a c : K) (F G H : K[X]) : Prop where
  f : F.natDegree ≤ 3
  g : G.natDegree ≤ 6
  h : H.natDegree ≤ 9
  p : (line₁ a c F 1).natDegree ≤ 2
  q : (line₂ a c F G 2).natDegree ≤ 4
  r : (line₃ a c F G H 3).natDegree ≤ 6

set_option maxHeartbeats 550000 in
theorem Pair.short (h : Pair P Q R f J a c p) (t : Clearing P Q Z) (w : Rows Z α F G H') :
    Short a c F G H' := by
  have h1 : F.natDegree ≤ 3 := by
    have := normalized_degree w.first w.nz
    apply trim (k := 3) (j := 2) (by omega) (by decide)
    intro i hi
    simpa [line₁,jet,Nat.choose] using
      h.line₁_zero t w (i := i) (n := 0) (m := 0) (by omega) (by decide)
  have v1 : (line₁ a c F 1).natDegree ≤ 2 := by
    have hd : (line₁ a c F 1).natDegree ≤ 4 := by
      unfold line₁ jet
      compute_degree
      all_goals have := span_degree (K := K); omega
    apply trim (k := 3) (j := 3) (by omega) (by decide)
    intro i hi
    simpa only [pow_zero,mul_one] using
      h.line₁_zero t w (i := i) (n := 0) (m := 1) (by omega) (by decide)
  have h2 : G.natDegree ≤ 6 := by
    have := normalized_degree w.second w.nz
    apply trim (k := 5) (j := 3) (by omega) (by decide)
    intro i hi
    simpa [line₂,jet,Nat.choose] using
      h.line₂_zero t w (i := i) (n := 0) (m := 0) (by omega) (by decide)
  have v2 : (line₂ a c F G 2).natDegree ≤ 4 := by
    have hd : (line₂ a c F G 2).natDegree ≤ 8 := by
      unfold line₂ jet
      compute_degree
      all_goals have := span_degree (K := K); omega
    apply trim (k := 5) (j := 5) (by omega) (by decide)
    intro i hi
    simpa only [pow_zero,mul_one] using
      h.line₂_zero t w (i := i) (n := 0) (m := 2) (by omega) (by decide)
  have h3 : H'.natDegree ≤ 9 := by
    have := normalized_degree w.third w.nz
    apply trim (k := 7) (j := 4) (by omega) (by decide)
    intro i hi
    simpa [line₃,jet,Nat.choose] using
      h.line₃_zero t w (i := i) (n := 0) (m := 0) (by omega) (by decide)
  have v3 : (line₃ a c F G H' 3).natDegree ≤ 6 := by
    have hd : (line₃ a c F G H' 3).natDegree ≤ 12 := by
      unfold line₃ jet
      compute_degree
      all_goals have := span_degree (K := K); omega
    apply trim (k := 7) (j := 7) (by omega) (by decide)
    intro i hi
    simpa only [pow_zero,mul_one] using
      h.line₃_zero t w (i := i) (n := 0) (m := 3) (by omega) (by decide)
  exact ⟨h1,h2,h3,v1,v2,v3⟩

end J2.DoubleSeven
