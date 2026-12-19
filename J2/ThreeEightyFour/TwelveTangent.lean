module

public import J2.ThreeEightyFour.TwelveSlide

/-! # Dilation of the terminal angle solves the linearized equation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {A B D E : K[X]}

/-- Infinitesimal scaling of the value and of the angular coordinate. -/
def dilate (m n : ℕ) (c : K) (A : K[X]) : K[X] :=
  C (2*c)*((n-5:K[X])*X*derivative A + (m:K[X])*A)

omit [CharZero K] [IsAlgClosed K] in
theorem linear_dilate (he : 2*A*derivative B-3*derivative A*B = C J) (n : ℕ) (c : K) :
    Linear n A B (dilate 2 n c A) (dilate 3 n c B) := by
  have hh := congrArg derivative he
  simp only [map_sub,derivative_mul,derivative_ofNat,derivative_C] at hh
  unfold Linear dilate
  simp only [derivative_mul,map_add,map_sub,derivative_natCast,derivative_ofNat,derivative_C,
    derivative_X,Nat.cast_ofNat]
  linear_combination C (2*c)*(n-5:K[X])*X*hh

omit [CharZero K] [IsAlgClosed K] in
theorem parity_dilate (he : A.comp (-X) = A) (ho : B.comp (-X) = -B) (n : ℕ) (c : K) :
    (dilate 2 n c A).comp (-X) = dilate 2 n c A ∧
    (dilate 3 n c B).comp (-X) = -dilate 3 n c B := by
  have hp := Symmetric.slope he
  have hq := symmetric_derivative ho
  unfold Symmetric at hq
  simp only [dilate,mul_comp,add_comp,sub_comp,ofNat_comp,Nat.cast_ofNat,natCast_comp,C_comp,
    X_comp,he,ho,hp,hq]
  constructor <;> ring

omit [CharZero K] [IsAlgClosed K] in
theorem dilate_coeff (m n j : ℕ) (c : K) (A : K[X]) :
    (dilate m n c A).coeff j = 2*c*((n-5:K)*j+m)*A.coeff j := by
  have h : (X * derivative A).coeff j = (j:K)*A.coeff j := by
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]
  rw [dilate,coeff_C_mul,coeff_add,mul_assoc _ X,
    show (n-5:K[X]) = C (n-5:K) by rw [map_sub,map_natCast,map_ofNat],coeff_C_mul,h,
    show (m:K[X]) = C (m:K) by rw [map_natCast],coeff_C_mul]
  ring

omit [IsAlgClosed K] in
theorem Terminal.tangent (h : Terminal U V J) (hm : Matches U V n) (hn : n%2 = 1)
    (hh : ∀ j, 6 < j → (n+j)%2 = 1 → entry U n j = 0)
    (he : entry U n 6 = a*((n-5:K)*6+2)*(border U).coeff 6) :
    coeffX (U-mirror U) n = dilate 2 n a (border U) ∧
    coeffX (V+mirror V) n = dilate 3 n a (border V) := by
  have hd : (coeffX (U-mirror U) n - dilate 2 n a (border U)).natDegree ≤ 4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_sub,dilate_coeff,coeffX_sub,coeff_sub,coeffX_coeff,coeffX_coeff,mirror_entry]
    by_cases hs : (n+j)%2 = 1
    · rw [(show Odd (n+j) from Nat.odd_iff.mpr hs).neg_one_pow]
      by_cases hj' : 6 < j
      · rw [hh j hj' hs,coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt hj')]
        ring
      rw [show j = 6 by omega,he,Nat.cast_ofNat,Nat.cast_ofNat]
      ring
    rw [(show Even (n+j) from Nat.even_iff.mpr (by omega)).neg_one_pow,top_odd h.even (by omega)]
    ring
  obtain ⟨hp,hq⟩ := parity U V n
  obtain ⟨hu,hv⟩ := parity_dilate h.even h.odd n a
  have hl := h.linear hm
  have hm' := linear_dilate h.base n a
  unfold Linear at hl hm'
  rw [(show Odd n from Nat.odd_iff.mpr hn).neg_one_pow,map_neg,map_one] at hp hq
  rw [← sub_eq_zero,← sub_eq_zero (a := coeffX (V+mirror V) n)]
  apply rigid (i := n) _ h.degree h.jn h.base hd h.even h.odd
  · rw [sub_comp,hp,hu,(show Odd n from Nat.odd_iff.mpr hn).neg_one_pow,map_neg,map_one]
    ring
  · rw [sub_comp,hq,hv,(show Odd n from Nat.odd_iff.mpr hn).neg_one_pow,map_neg,map_one]
    ring
  unfold Linear
  rw [map_sub,map_sub]
  linear_combination hl-hm'

end J2.ThreeEightyFour.Twelve
