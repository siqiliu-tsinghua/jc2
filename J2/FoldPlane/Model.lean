module

public import J2.FoldPlane.Order
public import J2.FoldPlane.Square

/-! # Changing the fourth row of the square root without changing the first ten source rows -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}
variable {H : Polynomial K} {A B D E M N : Plane K}

/-- Keep the first three rows of an approximate square root. The
    differences D and N begin three and six rows later, respectively. -/
structure Model (P Q A D N : Plane K) : Prop where
  first : P = A^2+D
  second : 2*Q = 2*A^3+3*A*D+N
  low : x K^3 ∣ D
  high : x K^6 ∣ N

theorem Expansion.model (h : Expansion P Q W A B N J) :
    Model P Q A (x K^3*B) (x K^6*N) := by
  refine ⟨h.first,?_,dvd_mul_right _ _,dvd_mul_right _ _⟩
  rw [h.second]; ring

theorem Model.formula (h : Model P Q A D N) :
    2*cross 8 12 P Q = 3*D*cross 8 4 D A + cross 8 12 P N := by
  have he := congrArg (cross 8 12 P) h.second
  rw [show (2:Plane K) = C 2 by rw [map_ofNat],
    show (3:Plane K) = C 3 by rw [map_ofNat],
    mul_assoc (C 3),cross_scale,cross_add,cross_add,cross_scale,cross_scale,
    show cross 8 12 P (A^3) = _ from cross_cube 8 4 P A,
    show cross 8 12 P (A*D) = _ from cross_mul 8 4 8 P A D,
    map_ofNat,map_ofNat] at he
  have h₁ : cross 8 4 P A = cross 8 4 D A := by
    rw [h.first,cross_swap,cross_add,
      show cross 4 8 A (A^2) = _ from cross_sq 4 4 A A,cross_self,cross_swap 4 8 A D]
    ring
  have h₂ : cross 8 8 P D = -(2*A*cross 8 4 D A) := by
    rw [h.first,cross_swap,cross_add,
      show cross 8 8 D (A^2) = _ from cross_sq 8 4 D A,cross_self,add_zero]
  rw [h₁,h₂] at he
  linear_combination he

variable [CharZero K]

theorem Model.low_rows (h : Model P Q A D N) :
    Agree 3 P (A^2) ∧ Agree 3 Q (A^3) := by
  constructor
  · rw [Agree,h.first,add_sub_cancel_left]; exact h.low
  apply Agree.cancel_left (R := 2) _ (by rw [map_ofNat]; norm_num)
  rw [Agree,h.second,add_assoc,add_sub_cancel_left]
  exact dvd_add (dvd_mul_of_dvd_right h.low _) ((pow_dvd_pow _ (by decide : 3 ≤ 6)).trans h.high)

theorem Model.change {D' : Plane K} (h : Model P Q A D N)
    (h' : Model U V (A+C z*diag K 4) D' N) (hd : Agree 7 D' D) :
    Agree 10 (cross 8 12 U V) (cross 8 12 P Q) := by
  apply Agree.cancel_left (R := 2) _ (by rw [map_ofNat]; norm_num)
  rw [h'.formula,h.formula]
  have hz : cross 8 4 D' (A+C z*diag K 4) = cross 8 4 D' A := by
    have ht : cross 8 4 D' (diag K 4) = 0 := by
      have ee := cross_diag 8 0 4 D' 1
      simp [cross,lateral,radial] at ee
      simpa [cross,lateral,radial] using ee
    rw [cross_add,cross_scale,ht,mul_zero,add_zero]
  rw [hz]
  apply Agree.add
  · rw [mul_assoc,mul_assoc (3:Plane K) D]
    apply Agree.mul (.refl _)
    rw [Agree,show D'*cross 8 4 D' A-D*cross 8 4 D A =
      (D'-D)*cross 8 4 D' A+D*cross 8 4 (D'-D) A by
        rw [cross_swap 8 4 (D'-D),cross_sub,cross_swap 8 4 D',cross_swap 8 4 D]; ring]
    have hl : x K^3 ∣ cross 8 4 D' A := by
      rw [cross_swap,dvd_neg]; exact cross_dvd _ _ _ h'.low
    have hh : x K^7 ∣ cross 8 4 (D'-D) A := by
      rw [cross_swap,dvd_neg]; exact cross_dvd _ _ _ hd
    exact dvd_add (show x K^(7+3) ∣ _ from by rw [pow_add]; exact mul_dvd_mul hd hl)
      (show x K^(3+7) ∣ _ from by rw [pow_add]; exact mul_dvd_mul h.low hh)
  have hu : Agree 4 U P := by
    rw [h.first,h'.first]
    exact ((show Agree 4 (A+C z*diag K 4) A by
      rw [Agree,add_sub_cancel_left]; exact dvd_mul_of_dvd_right (diag_dvd K 4) _).pow 2).add
      (hd.weaken (by decide))
  rw [Agree,cross_swap,cross_swap 8 12 P,neg_sub_neg,← cross_sub]
  exact cross_order _ _ h.high hu.symm

end J2.FoldPlane
