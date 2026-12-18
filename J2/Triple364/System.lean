module

public import J2.Triple364.Matrix

/-! # Reduction to a homogeneous system in each odd row below twenty-one -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}
variable {g F G U₀ V₀ : K[X]} {a₀ b₀ c₀ d₀ v₀ : K}

open Check.Horner

def active (m j : ℕ) : Bool :=
  if j < 5 then decide (10 ≤ m+5*j ∧ m+5*j ≤ 25 ∧ (m = 9 → j ≠ 3) ∧ (m = 15 → j ≠ 2))
  else decide (14 ≤ m+5*(j-5) ∧ m+5*(j-5) ≤ 35)

def system (m n j : ℕ) : List ℤ :=
  if n = 0 then
    if m = 5 then if j = 3 then [5] else if j = 4 then [-4] else [] else []
  else if m = 15 ∧ n = 2 then [] else raw m n j

variable [CharZero K]

theorem Frame.off (h : Frame P Q a₀ b₀ c₀ d₀ v₀) (he : EvenTo m (coeffX P))
    (u : K) (j : ℕ) (hh : active m j = false) :
    vector P Q u m j = 0 := by
  by_cases hj : j < 5
  · rw [active,ite_eq_left hj,decide_eq_false_iff_not] at hh
    rw [vector,ite_eq_left hj]
    suffices (coeffX P m).coeff j = 0 by rw [this,mul_zero]
    by_cases ho : m+5*j < 10 ∨ 25 < m+5*j
    · exact h.left.off ho
    rcases (show m = 9 ∧ j = 3 ∨ m = 15 ∧ j = 2 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.ninth he
    exact h.fifteenth he
  rw [active,ite_eq_right hj,decide_eq_false_iff_not] at hh
  rw [vector,ite_eq_right hj,h.right.off (by omega),mul_zero]

omit [CharZero K] in
theorem Frame.matrix (h : Frame P Q a₀ b₀ c₀ d₀ v₀) (hr : Root P Q u t)
    (he : EvenTo m (coeffX P)) (hv : EvenTo m (coeffX Q)) (ho : m%2 = 1)
    (hm : m < 21) (n : ℕ) : applyRow (system m) t (vector P Q u m) n = 0 := by
  by_cases hn : n = 0
  · subst n
    by_cases hi : m = 5
    · subst m
      have hs := h.square he (by decide) (by decide)
      rw [hr.scale] at hs
      norm_num [applyRow,Finset.sum_range_succ,system,val,vector]
      linear_combination u^5*hs
    simp [applyRow,system,hi,val]
  by_cases hx : m = 15 ∧ n = 2
  · simp [applyRow,system,hx,val]
  have hh := transform h.left h.right hr he hv ho n
  have hm' : (X*coeffX (localJac 10 14 P Q) m).coeff n = 0 := by
    rw [h.jac]
    simp only [source,coeffX_add,coeffX_x_vertical,show m ≠ 0 by omega,
      show m ≠ 10 by omega,show m ≠ 20 by omega,show m ≠ 21 by omega,
      ite_false,zero_add,add_zero]
    split
    · rw [show X*(C c₀*X) = C c₀*X^2 by ring,coeff_C_mul_X_pow,ite_eq_right (by omega)]
    simp
  rw [hm',mul_zero] at hh
  have hs := (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hr.unit)
  simpa only [applyRow,system,hn,hx,ite_false] using hs

end J2.Triple364
