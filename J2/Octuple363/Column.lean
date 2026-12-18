module

public import J2.Octuple363.Rows
public import J2.Octuple363.Patch

/-! # Normalizing the top diagonal before reading angular rows -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial Poles Residue
open scoped Classical

open Fold (Series jacWeight scale)

variable {K : Type*} [Field K] {P Q R H U V T G S : Plane K} {z b u v t J a : K}
    {f g p q : K[X]} {i j k l m n d h α β : ℕ} {M : ℕ → K[X]}
variable {F G' W : Series K}

def bracket (F G : Series K) := Fold.row F G (Fold.coeffs (jacWeight 7 11))

theorem bracket_top (F G : Series K) (hf : ∀ a > 5, F a 0 = 0) (hg : ∀ a > 8, G a 0 = 0) :
    bracket F G 13 0 = -F 5 0 * G 8 0 := by
  simp only [bracket,Fold.row,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero]
  rw [Finset.sum_eq_single_of_mem 5 (Finset.mem_range.mpr (by decide))]
  · norm_num [Fold.coeffs,jacWeight]
  intro a ha hne
  rcases lt_or_gt_of_ne hne with ha|ha
  · rw [hg _ (by omega),mul_zero]
  rw [hf _ ha,mul_zero,zero_mul]

theorem Board.column [CharZero K] (h : Board P Q b J) :
    read 56 P 0 0 = b^7 ∧ read 88 Q 0 0 = b^11 ∧ entry P 0 57 ≠ 0 := by
  have hp : border P = (X+C b)^7*X^56 := by rw [h.first,mul_pow,← pow_mul]
  have hq : border Q = (X+C b)^11*X^88 := by rw [h.second,mul_pow,← pow_mul]
  refine ⟨?_,?_,?_⟩
  · rw [At.read_eq (u := 56) (k := 0) (m := 0) (i := 0) (j := 56) (by unfold At; decide),
      entry,← border_coeff,hp,show 56 = 0+56 by decide,coeff_mul_X_pow,coeff_zero_eq_eval_zero]
    simp
  · rw [At.read_eq (u := 88) (k := 0) (m := 0) (i := 0) (j := 88) (by unfold At; decide),
      entry,← border_coeff,hq,show 88 = 0+88 by decide,coeff_mul_X_pow,coeff_zero_eq_eval_zero]
    simp
  rw [entry,← border_coeff,hp,show 57 = 1+56 by decide,coeff_mul_X_pow]
  have hb := h.bn
  have he : Polynomial.coeff ((X+C b)^7) 1 = (derivative ((X+C b)^7)).eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]; simp
  rw [he,derivative_pow]
  simp [hb]

variable [CharZero K] [IsAlgClosed K]

theorem Board.jac (h : Board P Q b J) (k m : ℕ) :
    bracket (read 56 P) (read 88 Q) k m = if k = 13 ∧ m = 0 then J else 0 := by
  have h₁ : Lower (8*7) P := h.tie.first
  have h₂ : Lower (8*11) Q := h.tie.second
  rw [bracket,read_jac h₁ h₂]
  change read _ (y K*localJac (↑(7*3:ℕ)) (↑(11*3:ℕ)) P Q) k m = _
  rw [h.equation,show y K*(MvPolynomial.C J*x K^((7+11)*3-2)) =
    MvPolynomial.C J*(x K^52*y K^1) by rw [pow_one]; ring]
  exact read_atom (a := 13) (d := 0) (by unfold At; decide) J

theorem Board.top (h : Board P Q b J) : entry P 20 1 ≠ 0 := by
  have hi := h.jac 13 0
  have hp (a) (h : 5 < a) : read 56 P a 0 = 0 := by rw [read,ite_eq_right (by omega)]
  have hq (a) (h : 8 < a) : read 88 Q a 0 = 0 := by rw [read,ite_eq_right (by omega)]
  rw [bracket_top _ _ hp hq,ite_eq_left ⟨rfl,rfl⟩] at hi
  exact neg_ne_zero.mp (left_ne_zero_of_mul (hi.trans_ne h.jn))

theorem Board.prepared (h : Board P Q b J) :
    ∃ V, Board P V b J ∧ entry V 32 1 = 0 := by
  refine ⟨_,h.shear (entry Q 32 1 / entry P 20 1),?_⟩
  rw [entry_sub,entry_scale,entry_pad P 20 1 12,div_mul_cancel₀ _ h.top,sub_self]

end J2.Octuple363
