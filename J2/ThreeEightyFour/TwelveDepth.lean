module

public import J2.ThreeEightyFour.TwelveSix
import J2.Twin.Rows

/-! # Degree of a homogeneous form from a nonzero light point -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {p : K[X]} {d k : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem homogeneous_border (h : zoom 1 1 P = x K^d*vertical f) :
    border P = C (f.coeff d)*X^d := by
  ext j
  rw [← zoom_diagonal,h,coeffX_x_vertical,coeff_C_mul,coeff_X_pow]
  split_ifs <;> simp_all only [coeff_zero,mul_zero,mul_one]

omit [CharZero K] [IsAlgClosed K] in
theorem depth_dvd (h : zoom 1 1 P = x K^d*vertical f)
    (hp : p.eval 0 ≠ 0) (hu : Light.Deep 8 (8*k) (translateY p P))
    (hd : 8*k ≤ d) : x K^(8*k) ∣ P := by
  apply dvd_raise (m := 0) (by simp) (Nat.zero_le _)
  intro i _ hi hg hh
  obtain ⟨G,rfl⟩ := hg
  rw [coeffX_of_pad] at hh
  have hg : zoom 1 1 G = x K^(d-i)*vertical f := by
    apply mul_left_cancel₀ (pow_ne_zero i (show x K ≠ 0 from MvPolynomial.X_ne_zero _))
    rw [map_mul,map_pow,show zoom 1 1 (x K) = x K by simp [zoom]] at h
    rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
  rw [map_mul,map_pow,show translateY p (x K) = x K by simp [translateY]] at hu
  have hz := under (i := i) (j := 0) (a := 8) (b := 1) (k := k)
    (by simpa only [Light.Deep,Nat.cast_mul,Nat.cast_ofNat] using hu :
      Bound (inward 8 1) (x K^i*translateY p G) (-((8:ℤ)*k))) (by omega)
  rw [← coeffX_coeff,coeffX_of_pad,coeff_zero_eq_eval_zero,
    translateY,border_subst,map_add,border_y,border_along,homogeneous_border hg] at hz
  simp [hp] at hz
  simp [homogeneous_border hg,hz] at hh

omit [CharZero K] [IsAlgClosed K] in
theorem depth_degree (h : zoom 1 1 P = x K^d*vertical f)
    (hp : p.eval 0 ≠ 0) (hu : Light.Deep 8 (8*k) (translateY p P))
    (hd : 8*k ≤ d) : f.natDegree ≤ d-8*k := by
  obtain ⟨G,rfl⟩ := depth_dvd h hp hu hd
  rw [map_mul,map_pow,show zoom 1 1 (x K) = x K by simp [zoom],
    show d = 8*k+(d-8*k) from (Nat.add_sub_of_le hd).symm,pow_add,mul_assoc] at h
  have t := zoom_degree G (d-8*k)
  rw [mul_left_cancel₀ (pow_ne_zero _ (show x K ≠ 0 from MvPolynomial.X_ne_zero _)) h,coeffX_x_vertical,ite_eq_left rfl] at t
  exact t

def step (m : ℕ) (P : Plane K) : Plane K :=
  radial m P - y K*MvPolynomial.pderiv 1 P

omit [IsAlgClosed K] [CharZero K] in
theorem step_zoom (m : ℕ) (P : Plane K) :
    zoom 1 1 (step m P) = radial m (zoom 1 1 P) := by
  simp [step,radial,zoom,pderiv_subst]
  ring

omit [IsAlgClosed K] [CharZero K] in
theorem step_translate (m : ℕ) (p : K[X]) (P : Plane K) :
    translateY p (step m P) =
      radial m (translateY p P) +
      (x K*along (derivative p)-(y K+along p))*MvPolynomial.pderiv 1 (translateY p P) := by
  rw [step,radial,radial,translateY_dx]
  simp [translateY,pderiv_subst,along_dy]
  ring

omit [IsAlgClosed K] [CharZero K] in
theorem step_depth {n : ℕ} (h : Light.Deep 8 (n+8) (translateY p P)) (m : ℕ) :
    Light.Deep 8 n (translateY p (step m P)) := by
  have hx : Light.Deep 8 n (MvPolynomial.pderiv 0 (translateY p P)) :=
    (Bound.partial h 0).mono (by simp [inward,dir]; omega)
  have hy : Light.Deep 8 n (MvPolynomial.pderiv 1 (translateY p P)) :=
    (Bound.partial h 1).mono (by simp [inward,dir])
  rw [step_translate,radial]
  exact (((h.mono (show n ≤ n+8 by omega)).dvd (dvd_mul_left _ _)).sub
    (hx.dvd (dvd_mul_left _ _))).add (hy.dvd (dvd_mul_left _ _))

end J2.ThreeEightyFour.Twelve
