module

public import J2.MixedRows.Shape

/-! # Isolating the mixed deviation after translating the root -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Residue Fold FoldPlane Sixteen

variable {K : Type*} [Field K] {T U V : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {P Q H A : Plane K} {c d : K}

def moved (c : K) (H : Plane K) := H + MvPolynomial.C (38*c)*diag K 4

theorem moved_border (c : K) (H : Plane K) : border (moved c H) = border H := by
  simp [moved,diag]

variable [CharP K 103]

theorem characteristic : (103:Plane K) = 0 := by
  rw [← map_ofNat (MvPolynomial.C : K →+* Plane K) 103,show (103:K) = 0 from
    (CharP.cast_eq_zero_iff K 103 103).mpr dvd_rfl,map_zero]

theorem square_move (c : K) (H : Plane K) :
    H^2+launch 4 (76*c) H+launch 8 (35*c^2) 1 =
      moved c H^2+MvPolynomial.C (33*c^2)*diag K 8 := by
  simp only [moved,launch,diag,map_mul,map_pow,map_ofNat]
  linear_combination -14*MvPolynomial.C c^2*x K^8*y K^8*characteristic (K := K)

theorem cube_move (c : K) (H : Plane K) :
    Agree 9 (H^3+launch 4 (11*c) (H^2)+launch 8 (4*c^2) H)
      (moved c H^3+MvPolynomial.C (-2*c^2)*(diag K 8*moved c H)) := by
  refine ⟨-54796*MvPolynomial.C c^3*x K^3*y K^12,?_⟩
  simp only [moved,launch,diag,map_mul,map_pow,map_neg,map_ofNat]
  linear_combination (-MvPolynomial.C c*x K^4*y K^4*H^2-
    42*MvPolynomial.C c^2*x K^8*y K^8*H)*characteristic (K := K)

theorem Shape.deviation (h : Shape T c) (g : Reduced T) (hp : tab P = T 8)
    (hq : tab Q = T 9) (hb : border P = angle 40^2) (hd : border Q = angle 40^3) :
    ∃ W, border W = angle 40 ∧
      Agree 9 P (W^2+MvPolynomial.C (33*c^2)*diag K 8) ∧
      Agree 9 Q (W^3+MvPolynomial.C (-2*c^2)*(diag K 8*W)) := by
  obtain ⟨hu,hv⟩ := h.expand g hp hq hb hd
  rw [square_move] at hu
  exact ⟨_,(moved_border ..).trans seed_border,hu,hv.trans (cube_move ..)⟩

end J2.MixedRows
