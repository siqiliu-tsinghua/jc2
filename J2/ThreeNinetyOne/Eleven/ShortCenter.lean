module

public import J2.ThreeNinetyOne.Eleven.ShortDegenerate

/-! # Use the reciprocal of the velocity as the inner scale -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)}

variable {y : ℕ → ResidueField O} {T : ResidueField O}

variable {R : Polynomial (ResidueField O)}

theorem dilate_zero (hw : w.coeff 0 = 1) : Good.dilate 0 w = 1 := by
  ext i
  rw [coeff_dilate,coeff_one]
  split
  next hi => rw [hi,hw,pow_zero,mul_one]
  next hi => rw [zero_pow hi,mul_zero]

theorem Stage.form [CharZero K] [CharP (ResidueField O) 7] [IsAlgClosed K]
    (st : Stage O f g h r t l w v z c e δ P Q H D) (sc : Zoom O δ v z ε B V Z)
    (hc : Cubic P Q R A) :
    B ≠ 0 ∧ Form (Good.dilate B P) (Good.dilate B Q) (Good.dilate B R) (Good.dilate B H)
      V Z (A*B^3) := by
  have hh := st.full sc hc
  have hb : B ≠ 0 := by
    intro hz
    exact hh.nonconstant (by simp [hz]) (by rw [hz,dilate_zero st.roots.h0])
  exact ⟨hb,hh.form (mul_ne_zero hc.nz (pow_ne_zero _ hb))⟩

theorem Stage.center [CharZero K] [CharP (ResidueField O) 7] [IsAlgClosed K]
    (st : Stage O f g h r t l w v z c e δ P Q H D) (hc : Cubic P Q R A) :
    ∃ B, Zoom O δ v z v⁻¹ B 1 0 := by
  obtain ⟨ε,B,V,Z,sc⟩ := st.zoom
  obtain ⟨_,hh⟩ := st.form sc hc
  have hv := right_ne_zero_of_mul (sc.vel.ne hh.nz)
  have hn := sc.nz
  have hu := sc.vel.inv hh.nz
  refine ⟨V⁻¹*B,inv_ne_zero hv,by simpa using st.vel,?_,
    by rw [inv_mul_cancel₀ hv]; exact Red.one O,?_,by simp⟩
  · convert hu.mul sc.inner using 1
    field_simp
  have he := (hu.pow 2).mul sc.gap
  rw [hh.gap,mul_zero] at he
  convert he using 1
  field_simp

theorem outer_change (hn : δ ≠ 0) (hm : ε ≠ 0) (he : Red O (ε*δ⁻¹) B) (hb : B ≠ 0)
    (hp : RedPoly O (outer n δ f) (X^n*P)) :
    RedPoly O (outer n ε f) (X^n*Good.dilate B P) := by
  have hx : Good.dilate (ε*δ⁻¹) (Good.dilate δ f) = Good.dilate ε f := by
    ext i
    rw [coeff_dilate,coeff_dilate,coeff_dilate,mul_assoc,← mul_pow,
      mul_left_comm δ ε,mul_inv_cancel₀ hn,mul_one]
  have hh := ((he.inv hb).pow n).const.mul (hp.dilate he)
  rw [outer,map_mul,dilate_C,hx,← mul_assoc,← map_mul,← mul_pow,
    show (ε*δ⁻¹)⁻¹*δ⁻¹=ε⁻¹ by field_simp,
    map_mul,map_pow (Good.dilate B),dilate_X,mul_pow,← map_pow,← mul_assoc,← mul_assoc,← map_mul,← mul_pow,
    inv_mul_cancel₀ hb,one_pow,map_one,one_mul] at hh
  exact hh

def leftShape (K : Type*) [Field K] : K[X] := L 1 * L (-1)^7 * L (-3)^7

theorem Stage.renormalize [CharZero K] [CharP (ResidueField O) 7] [IsAlgClosed K]
    (st : Stage O f g h r t l w v z c e δ P Q H D)
    (hc : Cubic P Q R A) (ha : A^7 = -D) (sc : Zoom O δ v z v⁻¹ B 1 0) :
    Frame O f g v⁻¹ (leftShape (ResidueField O)) (L 1^3) 1 := by
  obtain ⟨hb,hh⟩ := st.form sc hc
  have hp : Good.dilate B P = leftShape (ResidueField O) := by simpa [leftShape] using hh.small
  have he : B^21*D = 1 := by
    have hx := congrArg (fun a => a^7) hh.param
    rw [mul_pow,ha,← pow_mul,neg_mul,mul_comm D] at hx
    norm_num at hx
    exact hx
  have fr := st.frame
  rw [← hp,← hh.large]
  refine ⟨sc.nz,sc.small,?_,outer_change fr.nz sc.nz sc.inner hb fr.left,
    outer_change fr.nz sc.nz sc.inner hb fr.right,by simp [coeff_dilate,fr.p],
    by simp [coeff_dilate,fr.q],(Good.dilate_degree ..).trans fr.dp,
    (Good.dilate_degree ..).trans fr.dq,fun h => (one_ne_zero h).elim⟩
  have ht := (sc.inner.pow 21).mul fr.seven
  rw [he] at ht
  convert ht using 1
  rw [← mul_assoc,← mul_pow,mul_assoc,inv_mul_cancel₀ fr.nz,mul_one]

end Short

end J2.ThreeNinetyOne.Eleven
