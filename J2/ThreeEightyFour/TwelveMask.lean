module

public import J2.ThreeEightyFour.TwelveWeight

/-! # A quadratic weight adapted to the two light arcs -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {c t : K} {p q : K[X]} {k d : ℕ}

def mask (z b c : K) : Plane K :=
  MvPolynomial.C ((z^2)⁻¹)*(MvPolynomial.C (z^2) + MvPolynomial.C c*x K^2 - (y K-MvPolynomial.C z-MvPolynomial.C b*x K)^2)

omit [IsAlgClosed K] [CharZero K] in
theorem mask_level (z b c : K) : Level (dir 1 1) (mask z b c) 2 := by
  have hx : Bound (dir 1 1) (x K) 1 := bound_x _ _
  have hy : Bound (dir 1 1) (y K) 1 := bound_y _ _
  have hl := (hy.sub ((bound_C _ z).mono (by decide : (0:ℤ) ≤ 1))).sub (hx.C_mul b)
  exact (((bound_C _ (z^2)).mono (by decide : (0:ℤ) ≤ 2)).add ((hx.pow 2).C_mul c) |>.sub
    (hl.pow 2)).C_mul _

omit [IsAlgClosed K] [CharZero K] in
theorem mask_read (hz : z ≠ 0) (b c : K) :
    zoom 1 1 (center z (mask z b c)) =
      1+x K^2*vertical (C ((z^2)⁻¹)*(C c-(X-C b)^2)) := by
  have he : MvPolynomial.C ((z^2)⁻¹)*MvPolynomial.C (z^2) = (1:Plane K) := by
    rw [← map_mul,inv_mul_cancel₀ (pow_ne_zero _ hz),map_one]
  simp only [center,zoom,mask,map_add,map_mul,map_sub,map_pow,vertical_C,vertical_X,
    subst_C,subst_x,subst_y,pow_one]
  rw [map_pow MvPolynomial.C z] at he
  linear_combination he

omit [IsAlgClosed K] [CharZero K] in
theorem short_arc (hp : p.eval 0 = 0) (hb : p.coeff 1 = b)
    (hc : k = 3 → p.coeff 2 = t) (hk : k ≤ 3) :
    X^k ∣ p-C b*X-C t*X^2 := by
  rw [← coeff_zero_eq_eval_zero] at hp
  apply X_pow_dvd_iff.mpr
  intro j hj
  have : j ≤ 2 := by omega
  interval_cases j
  · simp [hp]
  · simp [hb]
  simp [hc (by omega)]

omit [IsAlgClosed K] [CharZero K] in
theorem mask_arc (hw : w^2 = z^2) (hp : p.eval 0 = 0) (hb : p.coeff 1 = b)
    (ht : k = 3 → p.coeff 2 = t) (hc : c = 2*w*t) (hk : k ≤ 3) :
    x K^k ∣ zoom 8 1 (translateY (p+C (z+w)) (mask z b c)) := by
  obtain ⟨q,hq⟩ := short_arc hp hb ht hk
  have he : along p =
      x K^k*along q + MvPolynomial.C t*x K^2 + MvPolynomial.C b*x K := by
    rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp hq),map_add,map_add,map_mul,map_mul,
      map_mul,map_pow,map_pow,along_X,along_C,along_C]
  let U := x K^(8-k)*y K+along q
  have hu : zoom 8 1 (translateY (p+C (z+w)) (y K-MvPolynomial.C z-MvPolynomial.C b*x K)) =
      MvPolynomial.C w + MvPolynomial.C t*x K^2 + x K^k*U := by
    have hi : x K^k*x K^(8-k) = x K^8 := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
    simp only [translateY,zoom,subst_y,map_sub,map_add,subst_C,map_mul,subst_x,subst_along,
      along_C,pow_one,he,map_pow]
    unfold U
    linear_combination -y K*hi
  unfold mask
  rw [map_mul,map_mul]
  apply dvd_mul_of_dvd_right
  rw [map_sub,map_sub,← hw,hc]
  simp only [map_pow,hu]
  simp only [translateY,zoom,subst_C,subst_x,map_mul,map_pow,map_add,map_ofNat,pow_one]
  refine ⟨-(x K^(4-k)*MvPolynomial.C t^2+
    2*(MvPolynomial.C w+MvPolynomial.C t*x K^2)*U+x K^k*U^2),?_⟩
  have hi : x K^k*x K^(4-k) = x K^4 := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  linear_combination MvPolynomial.C t^2*hi

end J2.ThreeEightyFour.Twelve
