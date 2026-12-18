module

public import J2.Octuple363.Scheme

/-! # Independent dilations along both axes of the finite chart -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

open Fold (Series Kernel jacWeight scale)
variable {K : Type*} [Field K] {F G W : Series K} {k m n d t : ℕ}
variable {T U : Charts K} {u v : K}


def resize (u v : K) (T : Charts K) : Charts K := fun t => scale 1 u v (T t)

theorem resize_at (u v : K) (T : Charts K) (t k m : ℕ) :
    resize u v T t k m = T t k m*u^k*v^m := by rw [resize,scale,mul_one]

theorem resize_row (u v : K) (T : Charts K) (t s k m : ℕ) :
    productRow (resize u v T t) (resize u v T s) k m =
      productRow (T t) (T s) k m * u^k * v^m := by
  rw [resize,resize,productRow,productRow,Fold.scaled,one_mul,one_mul,← mul_assoc]

theorem Scheme.resize (h : Scheme T) (u v : K) : Scheme (resize u v T) := by
  refine ⟨by simp [resize_at,h.first],by simp [resize_at,h.second],?_,?_,?_,?_,?_⟩
  · intro t k m hm hn
    rw [resize_at] at hn
    exact h.sparse _ _ _ hm (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
  · intro k m hm hn
    rw [Octuple363.resize,Octuple363.resize,bracket,Fold.scaled]
    change bracket (T 0) (T 1) k m * _ = _
    rw [h.jac _ _ hm hn,zero_mul]
  · intro t ht hu k m hc
    rw [resize_at,resize_row,h.link _ ht hu _ _ hc]
  · intro n hl hu k m hc
    rw [resize_at,resize_row,h.divide _ hl hu _ _ hc]
  rcases h.laws with hz|hz|⟨hz,he⟩
  · left; simp [resize_at,hz]
  · right; left; simp [resize_at,hz]
  right; right; constructor
  · intro n hl hu; simp [resize_at,hz _ hl hu]
  intro n hl hu
  simp only [resize_at]
  rw [show v^(n+2) = v^3*v^(n-1) by rw [← pow_add,show n+2 = 3+(n-1) by omega],pow_succ u]
  linear_combination u^n*u*(v^3*v^(n-1))*he n hl hu

theorem product_zero (F G : Series K) : productRow F G 0 0 = F 0 0*G 0 0 := by
  simp [productRow,Fold.row,Fold.coeffs]

theorem Scheme.origin (h : Scheme T) (ht : t ≤ 14) : T t 0 0 = 1 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases he : t ≤ 1
    · interval_cases t
      · exact h.first
      exact h.second
    by_cases hp : t ≤ 10
    · have hh : (pair t).1 < t ∧ (pair t).2 < t := by
        have : 2 ≤ t := by omega
        interval_cases t <;> decide
      rw [h.link t (by omega) hp _ _ (by decide),product_zero,ih _ hh.1 (by omega),
        ih _ hh.2 (by omega),one_mul]
    let n := t-10
    have ht' : 10+n = t := by dsimp [n]; omega
    have hd := h.divide n (by omega) (by omega) 0 0 (by unfold Cut; omega)
    rw [product_zero,ih _ (by omega) (by omega),ih (2+n) (by omega) (by omega),one_mul,ht'] at hd
    exact hd.symm

end J2.Octuple363
