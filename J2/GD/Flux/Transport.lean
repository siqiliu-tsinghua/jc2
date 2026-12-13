module

public import J2.GD.Flux.Extract
public import J2.Residue.Unpad

/-!
# The coefficient at exterior degree E+F

With nonpositive area exponent this coefficient of P times the radial
derivative of Q is affine in Y. A ramified change of variables scales
its value at zero by the ramification index.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Residue

variable {K : Type*} [Field K] {E F k a b : ℕ} {P Q : Plane K} {J : K} {c : ℤ}

theorem center_vertical (z : K) (f : Polynomial K) :
    center z (vertical f) = vertical (f.comp (Polynomial.X+Polynomial.C z)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,Polynomial.add_comp,map_add,hp,hq]
  | monomial i c =>
    simp [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.mul_comp,Polynomial.pow_comp,center]

theorem coeffX_center (P : Plane K) (z : K) (i : ℕ) :
    coeffX (center z P) i = (coeffX P i).comp (Polynomial.X+Polynomial.C z) := by
  induction i generalizing P with
  | zero => rw [coeffX_zero,coeffX_zero,border_center]
  | succ i ih =>
    obtain ⟨U,hu⟩ := x_dvd (show border (P-vertical (border P)) = 0 by simp)
    have he := sub_eq_iff_eq_add'.mp hu
    rw [he,map_add,center_vertical,map_mul,show center z (x K) = x K from subst_x _ _,
      coeffX_add,coeffX_add,coeffX_vertical,coeffX_vertical,ite_eq_right (by omega),
      ite_eq_right (by omega),zero_add,zero_add,← pow_one (x K),add_comm i,coeffX_pad,
      coeffX_pad,ih]

namespace GD

def fluxRow (E F : ℕ) (P Q : Plane K) := coeffX (P*J2.radial F Q) (E+F)

theorem flux_derivative (E F : ℕ) (P Q : Plane K) :
    Polynomial.derivative (fluxRow E F P Q) = -coeffX (localJac E F P Q) (E+F) := by
  rw [← divergence,coeffX_sub,coeffX_radial,← Nat.cast_add,Int.cast_natCast,sub_self,
    zero_mul,zero_sub,neg_neg,coeffX_dy]
  rfl

theorem flux_center (P Q : Plane K) (E F : ℕ) (z : K) :
    fluxRow E F (center z P) (center z Q) =
      (fluxRow E F P Q).comp (Polynomial.X+Polynomial.C z) := by
  unfold fluxRow
  rw [← coeffX_center,map_mul,center,radial_subst_y]
  simp [y]

theorem flux_entry (P Q : Plane K) (E F : ℕ) :
    (fluxRow E F P Q).eval 0 = entry (P*J2.radial F Q) (E+F) 0 := by
  rw [fluxRow,← Polynomial.coeff_zero_eq_eval_zero,coeffX_coeff]

theorem flux_scale (a b F : ℕ) (i : ℕ) (P Q : Plane K) :
    entry (P*((↑(b*F:ℕ):Plane K)*Q+weightedEuler (inward a b) Q)) i 0 =
      b * entry (P*J2.radial F Q) i 0 := by
  have he : P*((↑(b*F:ℕ):Plane K)*Q+weightedEuler (inward a b) Q) =
      (b:Plane K)*(P*J2.radial F Q) - vertical Polynomial.X*((a:Plane K)*P*pderiv 1 Q) := by
    simp only [weightedEuler,inward_zero,inward_one,Int.cast_neg,Int.cast_natCast,Nat.cast_mul,
      vertical_X,J2.radial]
    ring
  rw [he,← coeffX_coeff,coeffX_sub,coeffX_nat,coeffX_vertical_mul,
    ← coeffX_coeff,Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_eq_eval_zero]
  simp

theorem flux_zoom (hp : Bound (inward a b) P (-((a:ℤ)*k)))
    (ht : a*k ≤ b*E) (hb : 0 < b) (Q : Plane K) (F : ℕ) :
    (fluxRow (b*E-a*k) (b*F) (reindex (inward a b) (-((a:ℤ)*k)) 1 P)
      (zoom a b Q)).eval 0 = b * (fluxRow E F P Q).eval 0 := by
  rw [flux_entry,flux_entry,← Nat.cast_mul,
    ← entry_pad _ _ _ (a*k),← mul_assoc,← zoom_eq (by rw [Nat.cast_mul]; exact hp)]
  rw [show b*E-a*k+b*F+a*k = b*(E+F)+a*0 by rw [mul_add]; omega]
  have hr := (nonpos Q a b).reindex_external 1 (↑(b*F:ℕ))
  rw [add_zero,← zoom_zero,← zoom_zero,Int.cast_natCast] at hr
  rw [hr,← map_mul,entry_zoom a hb,flux_scale]

end GD
end J2
