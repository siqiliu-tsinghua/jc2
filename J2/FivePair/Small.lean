module

public import J2.FivePair.Functional
public import J2.Residue.ReadZoom
public import J2.Residue.CarryPowers

/-! # Weight cutoffs and removal of lower degree corrections -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

variable {L M H U V W : Plane K → K}


theorem Functional.before (h : Functional P Q m 256 i L)
    (hp : Bound (inward 3 4) P (-(↑(3*m:ℕ):ℤ)))
    (hq : Bound (inward 3 4) Q (-(↑(3*n:ℕ):ℤ)))
    (hm : 0 < m) (hg : x K^j ∣ zoom 3 4 G)
    (hi : 4*i+3*(m-1) < j+3*n) (hn : 3*m+(j+3*n) ≤ 4*256) : L G = 0 := by
  by_contra hh
  refine hi.not_ge ((h G).zoom_min hh hm (by decide : 0 < 3) (by decide : 0 < 4)
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hp) ?_ hn)
  rw [map_mul,zoom_eq (a := 3) (b := 4) (m := 3*n) (P := Q) (by simpa using hq),pow_add]
  exact mul_dvd_mul hg (dvd_mul_right _ _)

theorem in_x (U : Plane K) : x K^4 ∣ zoom 3 4 (x K*U) := by
  rw [map_mul,zoom,subst_x]
  exact dvd_mul_right _ _

theorem in_y (U : Plane K) : x K^3 ∣ zoom 3 4 (y K*U) := by
  rw [map_mul,zoom,subst_y,mul_assoc]
  exact dvd_mul_right _ _

theorem Functional.constant (h : Functional P Q 20 256 5 L)
    (hp : Bound (inward 3 4) P (-60)) (hq : Bound (inward 3 4) Q (-75))
    (hl : L 1 = 0) (G : Plane K) : L G = 0 := by
  have hx (U : Plane K) := h.before (m := 20) (n := 25) hp hq (by decide) (in_x U)
    (by decide) (by decide)
  have hy (U : Plane K) := h.before (m := 20) (n := 25) hp hq (by decide) (in_y U)
    (by decide) (by decide)
  obtain ⟨g,hg⟩ := X_dvd_iff.mpr (show (border G - C ((border G).coeff 0)).coeff 0 = 0 by simp)
  rw [h.on_border (by decide) hx (W := MvPolynomial.C ((border G).coeff 0)*1+y K*vertical g)
    (by simp; exact sub_eq_iff_eq_add'.mp hg),h.add (by decide),h.scale (by decide),hl,hy]
  ring

theorem Functional.correct (h : Functional P Q m 256 i L)
    (hi : i < 256) (hx : ∀ U, L (x K*U) = 0)
    (hg : border G = X^j-C c*X^(j-1)) (z : K) :
    L (center z G) = L (center z (y K^j)) - c*L (center z (y K^(j-1))) := by
  rw [h.on_border hi hx (W := center z (y K^j)-MvPolynomial.C c*center z (y K^(j-1)))
    (by simp [border_center,hg]),h.sub hi,h.scale hi]

namespace Functional

theorem shift (h : Functional P Q m 256 i L) (hi : i < 256) (z : K) :
    L (center z (y K^1)) = L (y K)+z*L 1 := by
  simpa [center] using h.add hi (y K) (MvPolynomial.C z*1) |>.trans
    (congrArg (L (y K) + ·) (h.scale hi z 1))

theorem shift_zero (h : Functional P Q m 256 i L) (hi : i < 256) :
    L (center (0:K) (y K^1)) = L (y K) := by rw [h.shift hi]; ring

theorem shift2 (h : Functional P Q m 256 i L) (hi : i < 256) (z : K) :
    L (center z (y K^2)) =
      L (y K^2) + 2*z*L (y K) + z^2*L 1 := by
  rw [show center z (y K^2) =
    y K^2 + MvPolynomial.C (2*z)*y K + MvPolynomial.C (z^2)*1 by
    simp only [center,map_pow,subst_y,map_mul,map_ofNat]; ring]
  simp only [h.add hi,h.scale hi]

theorem shift3 (h : Functional P Q m 256 i L) (hi : i < 256) (z : K) :
    L (center z (y K^3)) =
      L (y K^3) + 3*z*L (y K^2) + 3*z^2*L (y K) + z^3*L 1 := by
  rw [show center z (y K^3) =
    y K^3 + MvPolynomial.C (3*z)*y K^2 + MvPolynomial.C (3*z^2)*y K + MvPolynomial.C (z^3)*1 by
    simp only [center,map_pow,subst_y,map_mul,map_ofNat]; ring]
  simp only [h.add hi,h.scale hi]

theorem shift4 (h : Functional P Q m 256 i L) (hi : i < 256) (z : K) :
    L (center z (y K^4)) =
      L (y K^4) + 4*z*L (y K^3) + 6*z^2*L (y K^2) + 4*z^3*L (y K) + z^4*L 1 := by
  rw [show center z (y K^4) =
    y K^4 + MvPolynomial.C (4*z)*y K^3 + MvPolynomial.C (6*z^2)*y K^2 + MvPolynomial.C (4*z^3)*y K + MvPolynomial.C (z^4)*1 by
    simp only [center,map_pow,subst_y,map_mul,map_ofNat]; ring]
  simp only [h.add hi,h.scale hi]

end Functional

end J2.FivePair
