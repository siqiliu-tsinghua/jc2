module

public import J2.SevenReturn.Crest
public import J2.CommonRow.Short
public import J2.Poles.ReverseFace

/-! # A triple root and a simple root on the reverse chart -/

@[expose] public section
noncomputable section
namespace J2.SevenReturn
open Polynomial TwinTwelve Residue CommonRow

variable {K : Type*} [Field K] {P Q S T V U R W : Plane K} {J L N a b c d t : K}
    {m n e k i j : ℕ} {f g : Polynomial K}

abbrev rev (n : ℤ) := reindex (K := K) (dir 1 4) n 1

def lead (K : Type*) [Field K] : K[X] := X^3*(X-1)

theorem lead_monic : (lead K).Monic :=
  (monic_X.pow 3).mul (by simpa using monic_X_sub_C (1:K))

theorem lead_degree : (lead K).natDegree = 4 := by
  have hh : natDegree (X-1 : K[X]) = 1 := by simpa using natDegree_X_sub_C (1:K)
  rw [lead,natDegree_mul (pow_ne_zero _ X_ne_zero) (by simpa using X_sub_C_ne_zero (1:K)),
    natDegree_X_pow,hh]

theorem lead_zero : (lead K).rootMultiplicity 0 = 3 := by
  rw [lead,rootMultiplicity_mul (lead_monic (K := K)).ne_zero,rootMultiplicity_eq_zero (p := X-1) (by simp [IsRoot]),
    add_zero,order_pow X_ne_zero,row_order_zero,natTrailingDegree_X,mul_one]

theorem lead_one : (lead K).rootMultiplicity 1 = 1 := by
  rw [lead,rootMultiplicity_mul (lead_monic (K := K)).ne_zero,rootMultiplicity_eq_zero
    (by simp [IsRoot] : ¬(X^3:K[X]).IsRoot 1),zero_add]
  simpa using rootMultiplicity_X_sub_C_self (x := (1:K))

theorem top_row (h : TableEnd 1 4 3 e P) (j : ℕ) :
    (border (rev (↑(4*(4*e):ℕ)) P)).coeff j =
      if 3*e ≤ j ∧ j ≤ 4*e then entry P (4*(4*e-j)) j else 0 := by
  have hp : Bound (dir 1 4) P (↑(4*(4*e):ℕ)) := h.upper
  by_cases hj : j ≤ 4*e
  · rw [border_coeff,← entry,rev,hp.reindex_entry (i := 4*(4*e-j)) (by omega)]
    split
    · rfl
    · next hh =>
        by_contra hn
        have he := h.right _ (MvPolynomial.mem_support_iff.mpr hn)
        rw [wt_dir,idx_left,idx_right] at he
        omega
  rw [ite_eq_right (by omega)]
  apply coeff_eq_zero_of_natDegree_lt
  have hl : Level (dir 1 4) P (4*e) := hp.mono (by rw [dir_one]; omega)
  have ht := (h.monic.invert hl).border_degree
  have hs : (↑(4*(4*e):ℕ):ℤ) = ↑(4*e:ℕ)*4 := by omega
  rw [hs,rev,ht]
  omega

theorem leading_left (h : TableEnd 1 4 3 2 P) (hc : Crest P Q) :
    border (rev 32 P) = lead K^2 := by
  rw [show lead K^2 = X^8+C (-2)*X^7+X^6 by simp only [lead,map_neg,map_ofNat]; ring]
  ext j
  rw [show (32:ℤ) = ↑(4*(4*2):ℕ) by decide,top_row h,coeff_add,coeff_add,coeff_X_pow,
    coeff_C_mul_X_pow,coeff_X_pow]
  by_cases hj : 3*2 ≤ j ∧ j ≤ 4*2
  · rw [ite_eq_left hj]
    obtain ⟨h₁,h₂⟩ := hj
    interval_cases j <;> norm_num [hc.p,hc.s,show entry P 0 8 = 1 from Finite.head h]
  simp [hj,show j ≠ 8 by omega,show j ≠ 7 by omega,show j ≠ 6 by omega]

theorem leading_right (h : TableEnd 1 4 3 3 Q) (hc : Crest P Q) :
    border (rev 48 Q) = lead K^3 := by
  rw [show lead K^3 = X^12+C (-3)*X^11+C 3*X^10+C (-1)*X^9 by simp only [lead,map_neg,map_one,map_ofNat]; ring]
  ext j
  rw [show (48:ℤ) = ↑(4*(4*3):ℕ) by decide,top_row h,coeff_add,coeff_add,coeff_add,
    coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  by_cases hj : 3*3 ≤ j ∧ j ≤ 4*3
  · rw [ite_eq_left hj]
    obtain ⟨h₁,h₂⟩ := hj
    interval_cases j <;> norm_num [hc.q,hc.r,hc.t,show entry Q 0 12 = 1 from Finite.head h]
  simp [hj,show j ≠ 12 by omega,show j ≠ 11 by omega,show j ≠ 10 by omega,show j ≠ 9 by omega]

end J2.SevenReturn
