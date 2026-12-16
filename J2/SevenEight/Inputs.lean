module

public import J2.SevenEight.Reduction
public import J2.SevenEight.Symbols

/-! # Interpreting the table and its angular rows in the residue field -/

@[expose] public section
noncomputable section
namespace J2.SevenEight
open MvPolynomial Check

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}
    {u v w d r s : K}
    {σ : ℕ → K}

def data (P Q : Plane K) (a u v w b c t : K) (k : ℕ) : K :=
  if k < 200 then entry (if k < 81 then P else Q) (k%81/9) (k%9)
  else if k = 200 then a
  else coord P Q u v w b c t (.inl ⟨(k-201)%6,by omega⟩)

def inputs (P Q : Plane K) (a u v w b c t : K) (k : ℕ) :=
  data P Q a u v w b c t (decode k)

theorem read_p (i j : ℕ) (hi : i ≤ 7) (hj : j ≤ 7) :
    value (inputs P Q a u v w b c t) (code 7 i j) = entry P i j := by
  unfold inputs code
  norm_num
  rw [value_label _ (by omega)]
  unfold data
  rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  congr 1 <;> omega

theorem read_q (i j : ℕ) (hi : i ≤ 8) (hj : j ≤ 8) :
    value (inputs P Q a u v w b c t) (code 8 i j) = entry Q i j := by
  unfold inputs code
  norm_num
  rw [value_label _ (by omega)]
  unfold data
  rw [ite_eq_left (by omega),ite_eq_right (by omega)]
  congr 1 <;> omega

theorem read_lead : value (inputs P Q a u v w b c t) lead = a := by
  unfold inputs lead
  rw [value_label _ (by decide)]
  rfl

theorem read_param (i : Fin 6) :
    value (inputs P Q a u v w b c t) (label (201+i.val)) =
      coord P Q u v w b c t (.inl i) := by
  unfold inputs
  rw [value_label _ (by omega)]
  fin_cases i <;> rfl

theorem Wing.grid_ok (h : Wing e P)
    (hi : ∀ i j, i ≤ e → j ≤ e → value σ (code e i j) = entry P i j)
    (hs : e = 8 → entry P 1 7 = 0) :
    Represents σ (grid e) P := by
  intro i j
  unfold grid
  split
  · rename_i hn
    split
    · rename_i hh
      rw [hh.1,hh.2,h.top]; simp [value_one]
    split
    · rename_i hh
      rcases hh with hh | ⟨rfl,rfl⟩ | ⟨he,rfl,rfl⟩
      · simp [h.low i j hh]
      · simp [h.clean]
      · simp [hs he]
    simpa only [Int.cast_one,one_mul] using hi i j (by omega) (by omega)
  · simp [entry_zero h.degree (i := i) (j := j) (by omega)]

theorem Frame.grids (h : Frame P Q a u v w b c t) :
    Represents (inputs P Q a u v w b c t) (grid 7) P ∧
      Represents (inputs P Q a u v w b c t) (grid 8) Q :=
  ⟨h.left.grid_ok read_p (by omega),h.right.grid_ok read_q (fun _ => h.shear)⟩

theorem row_append (σ : ℕ → K) (p q : Row) :
    rowValue σ (p++q) = rowValue σ p + rowValue σ q := by simp [rowValue]

theorem Frame.angle (h : Frame P Q a u v w b c t) :
    Solution (inputs P Q a u v w b c t) cornerRows := by
  intro _ j
  have he : border (y K*localJac 7 8 P Q) = Polynomial.C a*Polynomial.X^4 := by
    rw [h.eqn]
    simp [source,moveY,bend]
    ring
  have ht := local_row h.grids.1 h.grids.2 7 8 0 j
  rw [entry,← border_coeff,he,Polynomial.coeff_C_mul_X_pow] at ht
  rw [cornerRows,row_append,ht]
  by_cases hj : j = 4 <;> simp [hj,rowValue,read_lead,value_one]

end J2.SevenEight
