module

public import J2.ThreeEightyFour.AtlasChainData
import J2.Residue.Lead

/-! # Two differences and the residual determinant -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}


def residual (P Q : Plane K) := P-y K*Q

def secondDiff (P Q R : Plane K) := residual (residual P Q) (residual Q R)

theorem band_y : band hor (-1) (y K) = Polynomial.X := by
  change col (face hor (hor 1) (y K)) = _
  rw [(isWeightedHomogeneous_X K hor 1).weightedHomogeneousComponent_same,col_y]

theorem ChainData.determinant (h : ChainData P Q S I M D z v d e) :
    residual I M ^ 2-secondDiff S I M*M = x K^9*D := by
  unfold secondDiff residual
  linear_combination h.det

theorem ChainData.first_pad (h : ChainData P Q S I M D z v d e) : x K ∣ residual S I := by
  apply x_dvd
  rw [residual,map_sub,map_mul,border_y,h.col_one,sub_self]

theorem ChainData.second_pad (h : ChainData P Q S I M D z v d e) (he : x K^2 ∣ residual S I) :
    x K^2 ∣ residual I M := by
  have hs : border S ≠ 0 := by
    rw [h.raw.start,bud_eq]
    exact pow_ne_zero 2 (twig_ne _ _)
  apply x_pow_cancel hs
  rw [show S*residual I M = I*residual S I+y K*(x K^9*D) by
    unfold residual
    linear_combination y K*h.det]
  exact dvd_add (dvd_mul_of_dvd_right he _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _) _)

theorem ChainData.fourth_pad (h : ChainData P Q S I M D z v d e) (he : x K^2 ∣ residual I M) :
    x K^4 ∣ secondDiff S I M := by
  apply x_pow_cancel_left h.m_nonzero
  rw [show secondDiff S I M*M = residual I M ^ 2-x K^9*D by linear_combination -h.determinant]
  have hh : x K^4 ∣ residual I M ^ 2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    exact pow_dvd_pow_of_dvd he 2
  exact dvd_sub hh (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _)

variable [CharZero K]

theorem ChainData.residual_s (h : ChainData P Q S I M D z v d e) : Bound hor (residual S I) (-5) := by
  have hh : Bound hor (residual S I) (-4) :=
    h.raw.s_order.sub ((bound_y _ _).mul h.i_order)
  apply band_drop hh (by decide)
  rw [residual,map_sub,band_prod (bound_y K hor) h.i_order (by decide),
    show hor 1 = -1 from rfl,band_y,h.along_one,sub_self]

theorem ChainData.residual_i (h : ChainData P Q S I M D z v d e) : Bound hor (residual I M) (-4) := by
  have hh : Bound hor (residual I M) (-3) :=
    h.i_order.sub ((bound_y _ _).mul h.m_order)
  apply band_drop hh (by decide)
  rw [residual,map_sub,band_prod (bound_y K hor) h.m_order (by decide),
    show hor 1 = -1 from rfl,band_y,h.along_two,sub_self]

theorem ChainData.diff_order [IsAlgClosed K] (h : ChainData P Q S I M D z v d e) : Bound hor (secondDiff S I M) (-6) := by
  have hh := (h.residual_i.pow 2).sub
    ((((bound_x K hor).pow 9).mul h.d_order).mono (by decide))
  rw [← h.determinant,sub_sub_cancel,mul_comm] at hh
  exact strip_factor h.m_top hh (by decide)

theorem ChainData.residual_size (h : ChainData P Q S I M D z v d e) : Bound (dir 1 1) (residual S I) 8 :=
  h.raw.root.sub ((bound_y _ _).mul h.i_size)

theorem ChainData.right_size (h : ChainData P Q S I M D z v d e) : Bound (dir 1 1) (residual I M) 7 :=
  h.i_size.sub ((bound_y _ _).mul h.m_size)

theorem ChainData.diff_size (h : ChainData P Q S I M D z v d e) : Bound (dir 1 1) (secondDiff S I M) 8 :=
  h.residual_size.sub ((bound_y _ _).mul h.right_size)

end J2.ThreeEightyFour.Atlas
