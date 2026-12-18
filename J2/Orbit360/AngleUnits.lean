module

public import J2.Orbit360.Geo
public import J2.Orbit360.Angular

/-! # Opposite support bounds for a pole and its unit -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Residue

variable {K : Type*} [Field K] {P Q R B V H Z T U : Plane K}
    {a b m n i j k l t r N M : ℕ} {c v : K} {w : Weight} {e : ℤ}


theorem pole_inv (hp : Bound (inward a b) B (-(↑(a*m:ℕ):ℤ)))
    (hb : MonicY B m) (ha : 0 < a) (hm : 0 < m) (l : ℕ) :
    ∃ W, Close l (ang a b (a*m) B*W) 1 ∧ Bound (dir 1 (-↑b)) (W-1) (-1) := by
  have hy : MonicY (y K^m) m := ⟨bound_y_pow _ _,by rw [slice_y_pow,ite_eq_left rfl]⟩
  apply accum (by decide)
  · have hu : Bound (inward a b) (y K^m) (-(↑(a*m:ℕ):ℤ)) := by
      exact ((bound_y K _).pow m).mono (by simp [mul_comm])
    have he : ang a b (a*m) (B-y K^m) = ang a b (a*m) B - 1 :=
      (map_sub ..).trans (by rw [← ang_y a b m]; rfl)
    rw [← he]
    exact (ang_low (hp.sub hu) (hb.sub hy) hm).mono (by
      rw [show a*m = a*(m-1)+a by rw [← Nat.mul_succ,show (m-1).succ = m by omega]]
      omega)
  rw [ang_read hp ha (j := m) (by simp),entry,← border_coeff,hb.border_top]

theorem regular_inv (hv : (border V).eval 0 ≠ 0) (ha : 0 < a) (b l : ℕ) :
    ∃ W, Close l (ang a b 0 V*W) 1 ∧ Bound (dir (-1) b) W 0 := by
  let c := (border V).eval 0
  have hx : entry (MvPolynomial.C c⁻¹*ang a b 0 V) 0 0 = 1 := by
    rw [entry_scale,ang_read (by simpa using nonpos V a b) ha (j := 0) (by simp),
      entry,← border_coeff,Polynomial.coeff_zero_eq_eval_zero]
    exact inv_mul_cancel₀ hv
  obtain ⟨Q,hQ,hb⟩ := accum le_rfl (((ang_nonpos a b V).C_mul c⁻¹).sub (flat_one _ _)) hx l
  refine ⟨MvPolynomial.C c⁻¹*Q,?_,?_⟩
  · rw [mul_left_comm,← mul_assoc]
    exact hQ
  exact (show Bound (dir (-1) b) Q 0 by simpa using hb.add (flat_one _ _)).C_mul _

theorem pole_close (hp : Bound (inward a b) P (-(↑(a*m:ℕ):ℤ)))
    (hb : Bound (inward a b) B (-(↑(a*m:ℕ):ℤ)))
    (he : P = B*V+x K^N*Z) (hl : a*m+l ≤ b*N) :
    Close l (ang a b (a*m) P) (ang a b (a*m) B*ang a b 0 V) := by
  apply Close.factor le_rfl
  apply (mul_dvd_mul_iff_left (pow_ne_zero (a*m) (show x K ≠ 0 from MvPolynomial.X_ne_zero _))).mp
  rw [mul_sub,← mul_assoc,← ang_unpad hp,← ang_unpad hb,← pow_add,he,← ang_zero]
  have hh : ang a b 0 (B*V+x K^N*Z) = ang a b 0 (B*V)+ang a b 0 (x K^N*Z) := map_add ..
  rw [hh,add_sub_cancel_left,ang_zero,ang_axis]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hl) _) _

theorem num_close (hb : Bound (inward a b) B (-(↑(a*m:ℕ):ℤ)))
    (he : Q = R*V+H*B+x K^N*T) (hl : l ≤ b*N) :
    Close l (ang a b 0 Q) (ang a b 0 R*ang a b 0 V+
      x K^(a*m)*ang a b 0 H*ang a b (a*m) B) := by
  apply Close.factor hl
  have hh (U W : Plane K) : ang a b 0 (U+W) = ang a b 0 U+ang a b 0 W := map_add ..
  rw [he,hh,hh,ang_zero,ang_zero,ang_zero,ang_unpad hb,ang_axis,
    ← mul_assoc (ang a b 0 H),mul_comm (ang a b 0 H),add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

end J2.Orbit360
