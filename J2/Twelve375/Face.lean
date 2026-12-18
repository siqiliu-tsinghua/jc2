module

public import J2.Twelve375.Code

/-! # The central equation after removing its forced power of the second variable -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}
variable {p : K} {t : Jet K} {d q r : K}

def upper (P : Plane K) (k l : ℕ) := entry P (2*l) (2*k-l)

theorem Plate.form (h : Plate P k p) :
    face (dir 1 2) (↑(4*k:ℕ)) P =
      ∑ l ∈ Finset.range (k+1), C (upper P k l)*(x K^(2*l)*y K^(2*k-l)) := by
  apply MvPolynomial.ext
  intro d
  obtain ⟨i,j,rfl⟩ : ∃ i j, d = idx i j := ⟨_,_,(idx_eta d).symm⟩
  change entry _ i j = entry _ i j
  rw [Check.entry_sum]
  simp only [entry_monomial]
  by_cases he : i+2*j = 4*k ∧ i+j ≤ 3*k
  · rw [entry_face (by rw [wt_dir,idx_left,idx_right]; omega),
      Finset.sum_eq_single_of_mem (2*k-j) (by rw [Finset.mem_range]; omega)]
    · rw [ite_eq_left (by omega),upper,show 2*(2*k-j)=i by omega,show 2*k-(2*k-j)=j by omega]
    intro l hl hn
    rw [ite_eq_right (by omega)]
  rw [Finset.sum_eq_zero]
  · rw [entry,coeff_face,wt_dir,idx_left,idx_right]
    split
    · exact entry_zero h.total (by omega)
    rfl
  intro l hl
  rw [Finset.mem_range] at hl
  rw [ite_eq_right (by omega)]

theorem Sheet.cubic (h : Sheet P 3 p) :
    p^3 + entry P 2 5*p^2 + entry P 4 4*p + entry P 6 3 = 0 := by
  by_cases h₀ : p = 0
  · simpa [h₀] using h.central h₀
  have he := h.edge
  rw [edgeValue,h.form] at he
  have ht : entry P 0 6 = 1 := h.lead
  norm_num [upper,Finset.sum_range_succ,ht] at he
  apply mul_left_cancel₀ (pow_ne_zero 3 h₀)
  apply C_injective (σ := Fin 2)
  simp only [map_mul,map_pow,map_add,map_zero]
  linear_combination he

theorem Sheet.quintic (h : Sheet Q 5 p) :
    p^5 + entry Q 2 9*p^4 + entry Q 4 8*p^3 + entry Q 6 7*p^2 + entry Q 8 6*p +
      entry Q 10 5 = 0 := by
  by_cases h₀ : p = 0
  · simpa [h₀] using h.central h₀
  have he := h.edge
  rw [edgeValue,h.form] at he
  have ht : entry Q 0 10 = 1 := h.lead
  norm_num [upper,Finset.sum_range_succ,ht] at he
  apply mul_left_cancel₀ (pow_ne_zero 5 h₀)
  apply C_injective (σ := Fin 2)
  simp only [map_mul,map_pow,map_add,map_zero]
  linear_combination he

open Check

theorem read_P (hi : i+j ≤ 9) :
    value (assign P Q t J d q r) (tag 3 i j) = entry P i j := by
  unfold assign tag
  rw [value_label _ (by simp [slot]; omega)]
  simp only [atSlot,slot,ite_true]
  split_ifs <;> try omega
  congr 1 <;> omega

theorem read_Q (hi : i+j ≤ 15) :
    value (assign P Q t J d q r) (tag 5 i j) = entry Q i j := by
  unfold assign tag
  rw [value_label _ (by simp [slot]; omega)]
  simp only [atSlot,slot,show (5:ℕ) ≠ 3 by decide,ite_false]
  split_ifs <;> try omega
  congr 1 <;> omega

theorem read_head (hi : i < 11) :
    value (assign P Q t J d q r) (label i) = atSlot P Q t J d q r i := by
  unfold assign
  rw [value_label _ (by omega)]

end J2.Twelve375
