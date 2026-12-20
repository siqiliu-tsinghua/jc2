module

public import J2.DoubleThirteen.Source

/-! # Excluding the polynomial pair in parabolic coordinates -/

@[expose] public section
noncomputable section
namespace J2.DoubleThirteen
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L F D A W C₀ : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open Octuple380 (curve)

structure Board (P Q : Plane K) : Prop where
  posP : Bound side P 4
  posQ : Bound side Q 6
  negP : Bound outer P 66
  negQ : Bound outer Q 99
  equation : ∃ (J d b e : K), J ≠ 0 ∧ d ≠ 0 ∧
    jac P Q = MvPolynomial.C J*(x K+curve d b e (y K))
  first : (border (rear 66 P)).natDegree = 14
  second : (border (rear 99 Q)).natDegree = 21
  zero : (border (rear 66 P)).rootMultiplicity 0 = 10
  light : ∀ z : K, z ≠ 0 → (border (rear 66 P)).rootMultiplicity z ≤ 2

variable [CharZero K] [IsAlgClosed K]

theorem Board.impossible (h : Board P Q) : False := by
  obtain ⟨J,d,b,e,hJ,hd,hj⟩ := h.equation
  let a := (border (rear 66 P)).leadingCoeff⁻¹
  have hn := ne_zero_of_natDegree_gt (h.first.symm ▸ (by decide : 0 < 14) :
      0 < (border (rear 66 P)).natDegree)
  have ha : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hn)
  let U := MvPolynomial.C a*P
  have hj' : jac U Q = MvPolynomial.C (a*J)*(x K+curve d b e (y K)) := by
    rw [show U = MvPolynomial.C a*P from rfl,jac_C_mul_left,hj,← mul_assoc,← map_mul]
  have hp : Bound side U 4 := h.posP.C_mul a
  have ht : Bound outer U 66 := h.negP.C_mul a
  have he : border (rear 66 U) = C a*border (rear 66 P) := by
    rw [rear,rear,show U = MvPolynomial.C a*P from rfl,reindex_C_mul,map_mul,border_C]
  have hm : (border (rear 66 U)).coeff 14 = 1 := by
    rw [he,coeff_C_mul,← h.first,coeff_natDegree]
    exact inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hn)
  have hg : (border (rear 99 Q)).coeff 21 ≠ 0 := by
    rw [← h.second,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by rw [h.second]; decide : 0 < (border (rear 99 Q)).natDegree))
  obtain ⟨R,r⟩ := table (main_monic hp ht rfl hm) (by decide) (γ := 5) (by decide)
    (level hp ht rfl) (level h.posQ h.negQ (m := 21) rfl)
  apply table_false r (main_degree h.posQ h.negQ rfl hg) (angle hp h.posQ hj' (mul_ne_zero ha hJ) hd)
  · rw [both hp (n := 66) rfl,both h.posQ (n := 99) rfl]
    exact reverse ht h.negQ hj'
  · rw [both hp (n := 66) rfl,he,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn),
      rootMultiplicity_C,zero_add,h.zero]
  intro z hz
  rw [both hp (n := 66) rfl,he,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn),
    rootMultiplicity_C,zero_add]
  exact h.light z hz

end J2.DoubleThirteen
