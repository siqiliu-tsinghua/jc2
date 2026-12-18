module

public import J2.Axis378.Model

/-! # Short coefficient sums for products with restricted support -/

@[expose] public section
noncomputable section
namespace J2.Axis378
open Residue Poles
open scoped Classical

open IntegralAxis IntegralThree TwoRoots MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T : Plane K} {f g A B R : Polynomial K}
    {z a b c d u v w J : K} {i j m n k e : ℕ}

abbrev Mask := ℕ → ℕ → Bool

def Fits (P : Plane K) (p : Mask) := ∀ i j, entry P i j ≠ 0 → p i j = true

def dx (p : Mask) : Mask := fun i j => p (i+1) j
def dy (p : Mask) : Mask := fun i j => p i (j+1)

variable {p q : Mask}

theorem Fits.dx' (h : Fits P p) : Fits (pderiv 0 P) (dx p) := by
  intro i j he
  rw [entry_dx] at he
  exact h _ _ (left_ne_zero_of_mul he)

theorem Fits.dy' (h : Fits P p) : Fits (pderiv 1 P) (dy p) := by
  intro i j he
  rw [entry_dy] at he
  exact h _ _ (left_ne_zero_of_mul he)

def pairs (p q : Mask) (i j : ℕ) :=
  ((List.range (i+1)).product (List.range (j+1))).filter fun d =>
    p d.1 d.2 && q (i-d.1) (j-d.2)

theorem Fits.product (hp : Fits P p) (hq : Fits Q q) (i j : ℕ)
    (l : List (ℕ × ℕ)) (he : pairs p q i j = l) :
    entry (P*Q) i j = (l.map fun d => entry P d.1 d.2 * entry Q (i-d.1) (j-d.2)).sum := by
  have hl : (pairs p q i j).Nodup :=
    List.Nodup.filter _ (List.nodup_range.product List.nodup_range)
  rw [← he,← List.sum_toFinset _ hl,entry_mul,← Finset.sum_product
    (f := fun d : ℕ × ℕ => entry P d.1 d.2 * entry Q (i-d.1) (j-d.2))]
  symm
  apply Finset.sum_subset
  · rintro ⟨k,m⟩ h
    simp [pairs] at h
    simp [h.1.1,h.1.2]
  rintro ⟨k,m⟩ h hn
  simp at h
  by_contra hh
  apply hn
  simp [pairs,h.1,h.2,hp _ _ (left_ne_zero_of_mul hh),hq _ _ (right_ne_zero_of_mul hh)]

def shape (e m n : ℕ) : Mask := fun i j =>
  decide (3*i+j ≤ n ∧ j ≤ m ∧ (j = m → i = e))

theorem Shape.fits (h : Shape F e m n) : Fits F (shape e m n) := by
  intro i j he
  have hw := h.weight _ (mem_support_iff.mpr he)
  have hh := h.height _ (mem_support_iff.mpr he)
  rw [wt_dir,idx_left,idx_right] at hw
  rw [wt_axis,idx_right] at hh
  refine decide_eq_true ⟨by omega,by omega,?_⟩
  rintro rfl
  exact h.only _ he

end J2.Axis378
