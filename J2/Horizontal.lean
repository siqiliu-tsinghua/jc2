module

public import J2.ShearDrop

/-! # Reading a horizontal row as a univariate polynomial -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {B A : ℕ}

/-- Evaluate at Y = 1. On a single horizontal row this preserves each X coefficient. -/
def row : Plane K →ₐ[K] Polynomial K :=
  aeval fun i : Fin 2 => if i = 0 then Polynomial.X else 1

@[simp] theorem row_x : row (x K) = Polynomial.X := by simp [row,x]
@[simp] theorem row_y : row (y K) = 1 := by simp [row,y]
@[simp] theorem row_C (c : K) : row (C c : Plane K) = Polynomial.C c := aeval_C _ _

theorem row_coeff (h : IsWeightedHomogeneous (axis 1) P B) (i : ℕ) :
    (row P).coeff i = P.coeff (idx i B) := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [map_add,Polynomial.coeff_add,hp,hq,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  | monomial m c hm =>
    change wt (axis 1) m = B at hm
    rw [wt_axis] at hm
    have he : m = idx i B ↔ i = m 0 := by
      constructor
      · intro hi
        rw [hi,idx_left]
      · intro hi
        exact exp_ext (by simp [hi]) (by rw [idx_right]; omega)
    rw [coeff_monomial,monomial_pair,map_mul,map_mul,map_pow,map_pow,row_C,row_x,
      row_y,one_pow,mul_one,Polynomial.coeff_C_mul_X_pow]
    simp only [he]

theorem row_coeff_mem (h : IsWeightedHomogeneous (axis 1) P B)
    {m : Exponent} (hm : m ∈ P.support) : (row P).coeff (m 0) ≠ 0 := by
  have he := wt_eq_of_mem h hm
  rw [wt_axis] at he
  rw [row_coeff h,show B = m 1 by omega,idx_eta]
  exact mem_support_iff.mp hm

theorem row_ne (h : IsWeightedHomogeneous (axis 1) P B) (hp : P ≠ 0) :
    row P ≠ 0 := by
  obtain ⟨m,hm⟩ := support_nonempty.mpr hp
  exact fun he => row_coeff_mem h hm (by rw [he]; simp)

theorem row_top (h : IsWeightedHomogeneous (axis 1) P B) (hp : P ≠ 0) :
    Top (axis 0) P (row P).natDegree := by
  have hm : idx (row P).natDegree B ∈ P.support := by
    rw [mem_support_iff,← row_coeff h,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (row_ne h hp)
  apply top_of_mem _ hm (by simp)
  intro m hm
  rw [wt_axis]
  exact Int.ofNat_le.mpr (Polynomial.le_natDegree_of_ne_zero (row_coeff_mem h hm))

theorem row_bottom (h : IsWeightedHomogeneous (axis 1) P B) (hp : P ≠ 0) :
    Top (-axis 0) P (-(↑(row P).natTrailingDegree)) := by
  have hm : idx (row P).natTrailingDegree B ∈ P.support := by
    rw [mem_support_iff,← row_coeff h,Polynomial.coeff_natTrailingDegree_ne_zero]
    exact row_ne h hp
  apply top_of_mem _ hm (by simp)
  intro m hm
  rw [wt_neg,wt_axis,neg_le_neg_iff]
  exact Int.ofNat_le.mpr
    (Polynomial.natTrailingDegree_le_of_ne_zero (row_coeff_mem h hm))

theorem row_deriv_x (P : Plane K) : row (pderiv 0 P) = Polynomial.derivative (row P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i ih =>
    rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,Polynomial.derivative_mul,ih]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · simp [show row (X 0 : Plane K) = Polynomial.X from row_x]
    · simp [show row (X 1 : Plane K) = 1 from row_y]

theorem row_deriv_y (h : IsWeightedHomogeneous (axis 1) P B) :
    row (pderiv 1 P) = B * row P := by
  have he := euler h
  simp [axis] at he
  have he' := congrArg row he
  simpa using he'

theorem row_jac (h : IsWeightedHomogeneous (axis 1) P B)
    (g : IsWeightedHomogeneous (axis 1) Q A) :
    row (jac P Q) = A * row Q * Polynomial.derivative (row P) -
      B * row P * Polynomial.derivative (row Q) := by
  rw [jac,map_sub,map_mul,map_mul,row_deriv_y h,row_deriv_y g,row_deriv_x,row_deriv_x]
  ring

theorem row_eigen (h : IsWeightedHomogeneous (axis 1) P B)
    (g : IsWeightedHomogeneous (axis 1) Q 1) (hj : jac P Q = P) :
    row Q * Polynomial.derivative (row P) -
      B * row P * Polynomial.derivative (row Q) = row P := by
  have he := row_jac (A := 1) h g
  rw [hj,Nat.cast_one,one_mul] at he
  exact he.symm

def translateX (c : K) : Plane K →ₐ[K] Plane K := subst (x K + C c) (y K)

theorem row_translate (c : K) (P : Plane K) :
    row (translateX c P) = (row P).comp (Polynomial.X + Polynomial.C c) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [translateX]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,Polynomial.add_comp]
  | mul_X p i ih =>
    rw [map_mul,map_mul,map_mul,ih,Polynomial.mul_comp]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · change _ * row (translateX c (x K)) = _ * (row (x K)).comp _
      simp [translateX]
    · change _ * row (translateX c (y K)) = _ * (row (y K)).comp _
      simp [translateX]

theorem translateX_keller (c : K) : Keller (x K + C c) (y K) := by
  apply keller_of_jac_one
  simp [x]

theorem translateX_auto (c : K) : IsAuto (x K + C c) (y K) := by
  rw [isAuto_iff_inverse]
  exact ⟨x K - C c,y K,by simp⟩

theorem translateX_hom (c : K) (h : IsWeightedHomogeneous (axis 1) P B) :
    IsWeightedHomogeneous (axis 1) (translateX c P) B :=
  homogeneous_subst h ((isWeightedHomogeneous_X K (axis 1) 0).add
    (isWeightedHomogeneous_C (axis 1) c)) (isWeightedHomogeneous_X K (axis 1) 1)

theorem translateX_bottom (c : K) (h : IsWeightedHomogeneous (axis 1) P B) (hp : P ≠ 0) :
    Top (-axis 0) (translateX c P) (-(↑((row P).rootMultiplicity c))) := by
  have hn := (map_ne_zero_iff _ (translateX_auto c).1).mpr hp
  have he := row_bottom (translateX_hom c h) hn
  rw [row_translate,← Polynomial.rootMultiplicity_eq_natTrailingDegree] at he
  exact he

end J2
