module

public import J2.TriplePair392.Read

/-! # The three columns of the source and its two extremal coefficients -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open Polynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

open Twisted TwoRoots

def bottom (f : Polynomial K) (a b c : K) := C a*f^2 + quad K^2*(C b*X + C c)

theorem source_col (f : Polynomial K) (a b c : K) (i : ℕ) :
    coeffX (source f a b c) i =
      (if i = 2 then quad K^22 * C a else 0) +
      (if i = 1 then quad K^22 * (-2*C a*f) else 0) +
      (if i = 0 then quad K^22 * bottom f a b c else 0) := by
  have he : source f a b c =
      x K^2 * vertical (quad K^22 * C a) +
      x K^1 * vertical (quad K^22 * (-2*C a*f)) +
      x K^0 * vertical (quad K^22 * bottom f a b c) := by
    simp only [source,bottom,map_add,map_mul,map_neg,map_pow,map_ofNat,vertical_C,vertical_X]
    ring
  rw [he,coeffX_add,coeffX_add,coeffX_x_vertical,coeffX_x_vertical,coeffX_x_vertical]

theorem bottom_deg (hf : f.natDegree ≤ 2) (a b c : K) :
    (bottom f a b c).natDegree ≤ 5 := by
  apply natDegree_add_le_of_degree_le
  · refine (natDegree_C_mul_le ..).trans ?_
    rw [natDegree_pow]
    omega
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_pow,quad_degree]
    have h : (C b*X+C c).natDegree ≤ 1 := by
      refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans ?_) ?_
      · rw [natDegree_X]
      · simp
    omega

theorem binary_quad (hg : g.natDegree ≤ n) :
    binary (-1:K) 1 (44+n) (quad K^22*g) =
      C ((-2)^44:K)*(X^22 * binary (-1:K) 1 n g) := by
  have h : binary (-1:K) 1 44 (quad K^22) = C ((-2)^44:K)*X^22 := by
    rw [← star_diag]
    exact binary_star K 22 22
  rw [binary.mul _ _ (by rw [natDegree_pow,quad_degree]) hg,h,mul_assoc]

theorem slot_high (f : Polynomial K) (a b c : K) (hi : 3 ≤ i) (j : ℤ) :
    slot i j (source f a b c) = 0 := by
  rw [slot,source_col,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),zero_add,zero_add,takeW_zero]

theorem slot_base (hf : f.natDegree ≤ 2) (a b c : K) :
    slot 0 7 (source f a b c) = 0 ∧ slot 0 (-7) (source f a b c) = 0 := by
  have hn := binary.degree (-1:K) 1 (bottom_deg hf a b c)
  constructor
  all_goals
    rw [slot,source_col,ite_eq_right (by decide),ite_eq_right (by decide),
      ite_eq_left rfl,zero_add,zero_add,takeW]
    split
    · rw [show 49+0 = 44+5 by decide,binary_quad (bottom_deg hf _ _ _),coeff_C_mul,
        coeff_X_pow_mul']
      norm_num [east,coeff_eq_zero_of_natDegree_lt (show
        (binary (-1:K) 1 5 (bottom f a b c)).natDegree < 6 by omega)]
    · rfl

theorem slot_two [CharZero K] (f : Polynomial K) (a b c : K) :
    slot 2 7 (source f a b c) = a/128 * (-2)^51 ∧
    slot 2 (-7) (source f a b c) = -(a/128) * (-2)^51 ∧
    slot 2 5 (source f a b c) = -7*(a/128) * (-2)^51 ∧
    slot 2 (-5) (source f a b c) = 7*(a/128) * (-2)^51 := by
  have hc : (1-X:Polynomial K)^7 = -(X+C (-1:K))^7 := by
    rw [map_neg,map_one]
    ring
  have hs (j : ℤ) (hj : Fits (49+2) j) :
      slot 2 j (source f a b c) =
        (C ((-2)^44:K)*(X^22*(C a*(1-X)^7))).coeff (east (49+2) j) := by
    rw [slot,source_col,ite_eq_left rfl,ite_eq_right (by decide),ite_eq_right (by decide),
      add_zero,add_zero,takeW,ite_eq_left hj,show 49+2 = 44+7 by decide,
      binary_quad (by rw [natDegree_C]; decide),binary.const]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    rw [hs _ (by unfold Fits east west; decide),hc,coeff_C_mul,coeff_X_pow_mul']
    rw [ite_eq_left (by decide),coeff_C_mul,coeff_neg,coeff_X_add_C_pow]
    norm_num [east,Nat.choose]
    ring

end J2.TriplePair392
