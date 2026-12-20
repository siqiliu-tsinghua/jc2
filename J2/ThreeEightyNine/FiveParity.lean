module

public import J2.ThreeEightyNine.FiveOrbit
import J2.Poles.OuterClock

/-! # Parity of the orders at a split below slope one -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {J z : K} {a b : ℕ}

namespace Six

omit [IsAlgClosed K] in
theorem even (h : localJac 6 9 P Q = MvPolynomial.C J*x K^17)
    (hp : Starts P 6) (hq : Starts Q 9) (ha : 0 < a) (hab : a < b)
    (hw : Bound (inward a b) P (-((a:ℤ)*6))) (hwide : Wide (front P 6 a b))
    (z : K) : 2 ∣ (col (front P 6 a b)).rootMultiplicity z := by
  let w := inward (↑a) (↑b)
  have hb : 0 < b := by omega
  have hx : w 0 ≠ 0 := by unfold w; rw [inward_zero]; omega
  have ht : Top w P (-((a:ℤ)*6)) := hp.top hw
  have hh : J2.Split P P (front P 6 a b) 1 1 6 a b := by
    refine ⟨hwide.ne,homogeneous_face _ _ _,hwide,hp.front_height ha b,1,1,
      one_ne_zero,one_ne_zero,?_⟩
    simp
  have hd : (faceCol w (-(a*6:ℤ)) P).natDegree = 6 := hh.degree hb
  have hq' : Q ≠ 0 := by rintro rfl; exact hq.ne (map_zero _)
  obtain ⟨D,ht'⟩ := top_exists w hq'
  have hz := ht'.bound _ (mem_face_iff.mp (hq.base (a:=a) (b:=b))).1
  unfold w at hz
  rw [wt_inward,idx_left,idx_right] at hz
  have hl : (faceCol w D Q).natDegree ≤ 9 := by
    obtain ⟨d,_,he,he'⟩ := ht'.faceCol_term hx
    unfold w at he
    rw [wt_inward,he'] at he
    have h₀ : 0 ≤ (b:ℤ) * d 0 := by positivity
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [← Nat.cast_le (α:=ℤ),Nat.cast_mul,Nat.cast_mul]
    omega
  have hj : Bound w (localJac 6 9 P Q) (17*w 0) := by
    rw [h]
    exact ((bound_x _ _).pow 17).C_mul _
  have hr := ht.localRel ht' hj (by unfold w; rw [inward_zero,inward_one]; omega)
  have h₁ : 0 < -(a*6:ℤ)-w 0*6 := by unfold w; rw [inward_zero]; omega
  have he := hr.degrees h₁ (ht.faceCol_ne hx) (ht'.faceCol_ne hx) (by omega)
  rw [hd] at he
  have h₂ := mul_le_mul_of_nonneg_left (show ((faceCol w D Q).natDegree:ℤ) ≤ 9 by omega) h₁.le
  have h₃ : D = -(a*9:ℤ) := by rw [he] at h₂; unfold w at h₂; rw [inward_zero] at h₂; omega
  have ho := hr.orders h₁ (ht.faceCol_ne hx) (ht'.faceCol_ne hx) (by omega) z
  have hh' : 2*((faceCol w D Q).rootMultiplicity z:ℤ) =
      3*((faceCol w (-(a*6:ℤ)) P).rootMultiplicity z:ℤ) := by
    apply mul_left_cancel₀ (ne_of_gt h₁)
    rw [show D-w 0*9 = -(a*9:ℤ)-w 0*9 by rw [h₃]] at ho
    linear_combination 2*ho
  change 2 ∣ (faceCol w (-(a*6:ℤ)) P).rootMultiplicity z
  omega

end Six

end J2.ThreeEightyNine.Eights
