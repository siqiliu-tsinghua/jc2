module

public import J2.FourHundred.Table
public import J2.RatioMoment.Global
public import J2.ThreeEightyFour.TripleCorrection
import J2.Triangular
import J2.Transfer.Arc

/-! # A simultaneous shear at the twenty-term face -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Third
open Polynomial Residue Poles RatioMoment PairColumns

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical
open ThreeEightyFour.TripleColumn

/-- After the common fourth-row correction, the leading terms are unchanged.
The new numerator comes from the corresponding shear of the original pair. -/
theorem change (g : Branch P Q H z 100 3 4 76 20 4 1 4 3 3)
    (h : Horizontal P Q T 3 4 80 20) (hz : (GD.unitLeading (col H)).rootMultiplicity 0 = 1) :
    ∃ (U V R : Plane K) (J : K), Face 3 4 4 3 20 U V (GD.unitLeading (col H)) J ∧
      x K^5 ∣ V^3-U^4 ∧ Keller P R ∧ Series (P^1) (R^1) U V 60 4 1 8 ∧
      Series (P^2) (R^2) (U^2) (V^2) 120 4 1 12 := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g
  let U := MvPolynomial.C a * reindex (mixed 4 1) 12 1 P
  let W := MvPolynomial.C b * reindex (mixed 4 1) 16 1 Q
  change Face 3 4 4 3 20 U W _ J at hf
  obtain ⟨c,hc⟩ := correct_row_face hf hz
  let t := (c/3)*a/b
  let R := Q-MvPolynomial.C t*P
  let V := MvPolynomial.C b * reindex (mixed 4 1) 16 1 R
  have hP : Bound (mixed 4 1) P 12 := g.leading_left.bound
  have hR : Bound (mixed 4 1) R 16 :=
    g.leading_right.bound.sub ((hP.C_mul _).mono (by decide))
  have hv : V = W-MvPolynomial.C (c/3)*(x K^4*U) := by
    unfold V R W U
    rw [map_sub,reindex_C_mul,hP.reindex_raise (by decide : (12:ℤ) ≤ 16) 1,
      show ((16:ℤ)-12).toNat = 4 from rfl,mul_sub,← mul_assoc,← map_mul,
      show b*t = c/3*a by unfold t; field_simp, map_mul]
    ring
  have d : Face 3 4 4 3 20 U V (GD.unitLeading (col H)) J := by
    refine { hf with second := ?_, equation := ?_ }
    · simp [hv,hf.second]
    change localJac 12 16 U V = MvPolynomial.C J*x K^25
    rw [hv,localJac_sub,localJac_C_mul _ _ _ _ (c/3),show localJac 12 16 U (x K^4*U) =
        x K^4*localJac 12 12 U U from localJac_pad (by decide : (12:ℤ) ≤ 16) 12 U U,
      show localJac 12 12 U U = 0 by unfold localJac;ring,mul_zero,mul_zero,sub_zero]
    exact hf.equation
  have hs := @powers_series K _ P R 3 4 20 4 1 4 a b (h.minimal.horizontal h.left)
    hP hR (by decide) ha hb d.power_top
  refine ⟨U,V,R,J,d,by rw [hv]; exact cube_shift c hc,?_,?_,?_⟩
  · simpa [R] using h.minimal.keller.shear t 1
  · have ht : Series (P^1) (R^1) (U^1) (V^1) 60 4 1 8 := hs (by decide) rfl
    rw [pow_one U,pow_one V] at ht
    exact @ht
  exact hs (by decide) rfl

end J2.FourHundred.Third
