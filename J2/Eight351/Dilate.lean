module

public import J2.Eight351.Sound

/-! # Dilation and normalization of the residual clock -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Cert
open Eightfold.Mother TripleClock

variable {K : Type*} [Field K] {σ : ℕ → K}
  {M R F G : K[X]} {z w d : K} {m n j k : ℕ}


variable {a b e q : K}

/-- Possible light and extra sites in a fibre with positive total weight. -/
def Shape (M R : K[X]) :=
  (M.natDegree < 3 ∧ R.natDegree < 7) ∨ (M.natDegree < 6 ∧ R.natDegree < 6)

def dilate (a b : K) (M : K[X]) := C a*M.comp (C b*X)

theorem dilate_degree (ha : a ≠ 0) (hb : b ≠ 0) (M : K[X]) :
    (dilate a b M).natDegree = M.natDegree := by
  rw [dilate,natDegree_C_mul ha,natDegree_comp,natDegree_C_mul_X _ hb,mul_one]

theorem dilate_eval (a b x : K) (M : K[X]) :
    (dilate a b M).eval x = a*M.eval (b*x) := by simp [dilate]

theorem change_variable (he : clockOp F M R = C d) {Y : K[X]} (hy : derivative Y = C b) :
    clockOp (F.comp Y) (M.comp Y) (R.comp Y) = C (d*b) := by
  have ht := congrArg (fun p : K[X] => p.comp Y) he
  simp only [clockOp,sub_comp,mul_comp,ofNat_comp,C_comp] at ht
  simp only [clockOp,derivative_comp,hy,map_mul]
  linear_combination C b*ht

theorem dilate_source (he : clockOp (cubic z w) M R = C d) (hd : d ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) {Z W : K}
    (hz : b*Z = z) (hw : b*W = w) :
    ∃ l ≠ (0:K), clockOp (cubic Z W) (dilate a b M) (dilate q b R) = C l := by
  have ht := change_variable he (Y := C b*X) (b := b) (by simp)
  have hf : (cubic z w).comp (C b*X) = C (b^3)*cubic Z W := by
    simp only [cubic,mul_comp,sub_comp,X_comp,C_comp,← hz,← hw,map_mul,map_pow]
    ring
  rw [hf] at ht
  refine ⟨a*q*(d*b)/b^3,div_ne_zero (mul_ne_zero (mul_ne_zero ha hq)
    (mul_ne_zero hd hb)) (pow_ne_zero 3 hb),?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 3 hb))
  rw [← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ hb),map_mul,map_mul]
  simp only [dilate,clockOp,derivative_mul,derivative_C] at ht ⊢
  linear_combination C a*C q*ht

end Cert

end J2.Eight351
